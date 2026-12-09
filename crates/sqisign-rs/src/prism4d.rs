//! PRISM-4D signing (exploration, level I): see `sqisign_verify::hd::prism4d`.
//!
//! The key is the compact format's. Signing draws salts until the hash
//! gives `(a_1, a_2)` with `q = 2^e − a_1^2 − a_2^2` prime, samples a
//! uniform left `O_0`-ideal `I_q` of norm `q`, and translates `I_sk ∩ I_q`:
//! its isogeny is `σ ∘ τ` with `τ: E_0 → E_vk` the secret isogeny and
//! `σ: E_vk → E_sig` of degree `q`. With `B' = σ(τ(B_0))` the pushed basis,
//! `M_sk` the change from the hinted basis of `E_vk` to `τ(B_0)` and
//! `M_sig` the change from the hinted basis of `E_sig` to `B'`, the action
//! of `σ` on the hinted bases is `M = M_sig^-1 M_sk (mod 2^f)`, its columns
//! the images of the two basis points; the signature carries three of its
//! entries modulo `2^r`.

use sqisign_verify::hd::prism4d::{
    prism4d_encode, prism4d_hash, prism4d_member, prism4d_salt_bytes, prism4d_sign_normalized,
    prism4d_tag_bytes,
};
use sqisign_verify::hd::{HdLevel, MAX_PK_WIRE_BYTES};

use crate::compact::{
    compact_public_key_to_bytes, hinted_basis, seeded, to_w, CompactPublicKey, CompactSecretKey,
    CompactSignError,
};
use crate::id2iso::{arbitrary_isogeny_evaluation, change_of_basis_matrix_tate};
use crate::mp::{Ibz, Rng};
use crate::quat::{Mat2x2, QuatIdeal};
use crate::sqisign::Params;
use sqisign_verify::ec::normalize::ec_apply_isomorphism;
use sqisign_verify::ec::point::ec_dbl_iter;
use sqisign_verify::ec::{EcBasis, EcChangeCoordMatrix, EcCurve, EcPoint};
use sqisign_verify::fp::Fp2;
use zeroize::Zeroizing;

/// What one signing call did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Prism4dSignStats {
    /// Salts hashed (each costs one hash and, for most, one trial division).
    pub candidates: u32,
    /// Ideal translations started (more than one when a translation or a
    /// basis failed and a fresh salt was drawn).
    pub translations: u32,
}

/// The six Montgomery models of `curve`, each as `(A', x_0, β)` with the
/// isomorphism `x ↦ (x − x_0) / β` onto `y^2 = x^3 + A' x^2 + x`: `x_0`
/// is the abscissa of the point of order 2 that goes to `(0, 0)` and
/// `β = ±(x(T) − x_0)` for a point `T` of order 4 above it, so that
/// `β^2 = 3 x_0^2 + 2 A x_0 + 1` and `A' = (3 x_0 + A) / β`. The three
/// points of order 4 are read off the basis `b` of the `2^f`-torsion.
/// `None` on a degenerate basis.
#[allow(clippy::type_complexity)]
fn montgomery_models<L: HdLevel>(
    curve: &mut EcCurve<L>,
    b: &EcBasis<L>,
) -> Option<[(Fp2<L>, Fp2<L>, Fp2<L>); 6]> {
    let f = L::TWO_ADIC_EXPONENT as usize;
    let affine = |p: &EcPoint<L>| -> Option<Fp2<L>> {
        (!bool::from(p.z.ct_is_zero())).then(|| p.x.mul(&p.z.inv()))
    };
    let mut out: [(Fp2<L>, Fp2<L>, Fp2<L>); 6] =
        core::array::from_fn(|_| (Fp2::zero(), Fp2::zero(), Fp2::zero()));
    for (k, pt) in [&b.p, &b.q, &b.pmq].into_iter().enumerate() {
        let t = ec_dbl_iter(pt, f - 2, curve);
        let x0 = affine(&ec_dbl_iter(&t, 1, curve))?;
        let beta = affine(&t)?.sub(&x0);
        if bool::from(beta.ct_is_zero()) {
            return None;
        }
        let a = x0.add(&x0).add(&x0).add(&curve.a).mul(&beta.inv());
        out[k] = (a.clone(), x0.clone(), beta.clone());
        out[k + 3] = (a.neg(), x0, beta.neg());
    }
    Some(out)
}

/// Move `curve` and the basis `b` of its `2^f`-torsion onto the canonical
/// Montgomery model (the largest of the six coefficients), or onto the
/// `model`-th of the six in its place (measurement only). `None` on a
/// degenerate basis.
fn to_montgomery_model<L: HdLevel>(
    curve: &mut EcCurve<L>,
    b: &mut EcBasis<L>,
    model: Option<usize>,
) -> Option<()> {
    let models = montgomery_models::<L>(curve, b)?;
    let k = match model {
        Some(k) => k % 6,
        None => (1..6).fold(0, |best, k| {
            if bool::from(models[best].0.less_than(&models[k].0)) {
                k
            } else {
                best
            }
        }),
    };
    let (a, x0, beta) = &models[k];
    let mut c = EcCurve::<L>::from_a(a)?;
    c.normalize_curve_and_a24();
    *curve = c;
    let m = EcChangeCoordMatrix {
        a: Fp2::one(),
        b: x0.neg(),
        c: Fp2::zero(),
        d: beta.clone(),
    };
    for pt in [&mut b.p, &mut b.q, &mut b.pmq] {
        ec_apply_isomorphism(pt, &m);
    }
    Some(())
}

/// Sign `msg`; writes the signature into `out` and returns its length.
pub fn prism4d_sign<L: HdLevel, const N: usize>(
    params: &Params<N>,
    pk: &CompactPublicKey<L>,
    sk: &CompactSecretKey<L, N>,
    msg: &[u8],
    entropy: &mut impl Rng,
    out: &mut [u8],
) -> Result<(usize, Prism4dSignStats), CompactSignError> {
    prism4d_sign_on_model(params, pk, sk, msg, entropy, out, None)
}

/// [`prism4d_sign`] with `E_sig` written on the `model`-th of its six
/// Montgomery models instead of the canonical one. Measurement only: it
/// produces the encodings the verifier's canonical-model rule removes.
pub fn prism4d_sign_on_model<L: HdLevel, const N: usize>(
    params: &Params<N>,
    pk: &CompactPublicKey<L>,
    sk: &CompactSecretKey<L, N>,
    msg: &[u8],
    entropy: &mut impl Rng,
    out: &mut [u8],
    model: Option<usize>,
) -> Result<(usize, Prism4dSignStats), CompactSignError> {
    use CompactSignError as E;
    let alg = &params.alg;
    let act = &params.act;
    let f = L::TWO_ADIC_EXPONENT;
    let two_f = Ibz::<N>::one().mul_2exp(f);
    let two_r = Ibz::<N>::one().mul_2exp(L::R);
    let mut stats = Prism4dSignStats::default();
    let mut rng = seeded(entropy, b"p4d").ok_or(E::Entropy)?;

    let mut pkb = [0u8; MAX_PK_WIRE_BYTES];
    let n = compact_public_key_to_bytes(pk, &mut pkb).ok_or(E::Encode)?;
    let pkb = &pkb[..n];
    let mut salt = [0u8; 64];
    let salt = &mut salt[..prism4d_salt_bytes::<L>()];

    for _ in 0..64 {
        // the hash: salts until the degree is prime
        let d = loop {
            if !rng.fill(salt) {
                return Err(E::Entropy);
            }
            stats.candidates += 1;
            let d = prism4d_hash::<L>(pkb, msg, salt);
            if prism4d_member::<L>(&d) {
                break d;
            }
        };
        let mut q =
            Ibz::<N>::from_le_bytes(&d.q.to_le_bytes()[..(L::E_EMBED as usize).div_ceil(8)]);
        q.set_bound(L::E_EMBED as i32 + 1);

        // a uniform ideal of norm q, pushed through the secret isogeny
        stats.translations += 1;
        let Some(i_q) = QuatIdeal::random_given_prime_norm(&q, alg, &mut rng).map(Zeroizing::new)
        else {
            continue;
        };
        let inter = Zeroizing::new(QuatIdeal::intersect_o0(&i_q, &sk.secret_ideal, None));
        let Some((mut e_sig, b_sig)) =
            arbitrary_isogeny_evaluation::<L, N>(&inter, alg, act, &mut rng)
        else {
            continue;
        };
        let mut b_sig = Zeroizing::new(b_sig);
        e_sig.normalize();
        // j(E_sig) in {0, 1728}: a fresh salt
        let j = e_sig.j_inv();
        if bool::from(j.ct_is_zero()) || bool::from(j.ct_equal(&Fp2::<L>::from_small(1728))) {
            continue;
        }
        if to_montgomery_model::<L>(&mut e_sig, &mut b_sig, model).is_none() {
            continue;
        }
        let Some((b_sig_can, hp, hq)) = hinted_basis::<L>(&e_sig) else {
            continue;
        };
        let Some(m_sig) = change_of_basis_matrix_tate::<L, N>(&b_sig_can, &b_sig, &mut e_sig, f)
            .map(Zeroizing::new)
        else {
            continue;
        };
        let (inv_sig, ok) = m_sig.inv_mod(&two_f);
        if !ok {
            return Err(E::NotInvertible);
        }
        let m: Zeroizing<Mat2x2<N>> =
            Zeroizing::new(Zeroizing::new(inv_sig).mul_mod(&sk.mat_bpkcan_to_bpk0, &two_f));
        let mut s = [
            m.0[0][0].modulo(&two_r),
            m.0[1][0].modulo(&two_r),
            m.0[0][1].modulo(&two_r),
            m.0[1][1].modulo(&two_r),
        ];
        // one of the four scalings u M, u^2 = 1 (mod 2^r)
        let half_r = Ibz::<N>::one().mul_2exp(L::R - 1);
        for step in 0..4 {
            if prism4d_sign_normalized::<L>(to_w(&s[0]), to_w(&s[1])) {
                break;
            }
            for x in s.iter_mut() {
                *x = if step % 2 == 0 {
                    // by −1
                    x.neg().modulo(&two_r)
                } else if x.is_odd() {
                    // by 1 + 2^(r−1)
                    x.add(&half_r).modulo(&two_r)
                } else {
                    x.clone()
                };
            }
        }
        let c_or_d = if s[0].is_odd() { &s[2] } else { &s[3] };
        let mut a_sig = e_sig.clone();
        a_sig.is_a24_computed_and_normalized = false;
        let len = prism4d_encode::<L>(
            &a_sig.a,
            hp,
            hq,
            to_w(&s[0]),
            to_w(&s[1]),
            to_w(c_or_d),
            salt,
            &d.tag[..prism4d_tag_bytes::<L>()],
            out,
        )
        .ok_or(E::Encode)?;
        return Ok((len, stats));
    }
    Err(E::NoGoodResponse)
}
