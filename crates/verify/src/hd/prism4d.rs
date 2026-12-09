//! PRISM-4D (exploration, level I): a hash-and-sign signature on the
//! dimension-4 verifier, with the two squares read off the hash.
//!
//! The message, the key and a salt are hashed to a pair `(a_1, a_2)`, `a_1`
//! odd and `a_2` even, both below `2^(e/2 − 1)`; the degree is
//! `q = 2^e − a_1^2 − a_2^2`, and the salt is accepted when `q` is prime.
//! The signature is an isogeny `σ: E_vk → E_sig` of degree `q`, given by
//! `E_sig` and the action of `σ` on the hinted basis of `E_vk[2^r]`,
//! `r = e/2 + 2`. The verifier embeds `σ` in the `2^e`-isogeny of
//! `E_vk^2 × E_sig^2` of SQIsignHD with `(a_1, a_2)` from the hash: no
//! Cornacchia, no auxiliary isogeny, no challenge isogeny.
//!
//! The digest has `2 (e/2 − 2)` bits: 192 at level I with `e = 196`.
//!
//! Wire format (whole bytes): `A_sig | hint_P | hint_Q | a | b | c_or_d |
//! salt | tag`, the scalars in `⌈r/8⌉` bytes each. The decoder rejects a
//! wrong length, a coordinate not below `p`, a scalar not below `2^r`, and
//! the three other scalings of the matrix by a square root of 1 modulo
//! `2^r` (the first odd one of `a`, `b` must be below `2^(r−2)`). The hints are checked canonical by the chain's setup.
//!
//! The chain's setup also requires `A(E_sig)` to be the canonical
//! Montgomery coefficient of its curve (the largest of the six, as
//! `NormalizeMontgomery` gives it) and `j(E_sig) ∉ {0, 1728}`.
//!
//! Primality of `q`: trial division, then `λ` Miller-Rabin rounds whose
//! bases are `SHAKE256("PRISM4D-mr-v0" || q)`. With the hash a random
//! oracle the bases of a `q` are independent of it, so a composite `q`
//! passes with probability at most `4^-λ`, whatever salt gave it.

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

use crate::fp::Fp2;

use super::goodness::MR_BASES;
use super::hd_verify::HdReject;
use super::params::{pk_wire_bytes, HdLevel};
use super::self_contained::{prism4d_check, HdVerifyOptions, Prism4dInput, MAX_GLUING_M};
use super::uint::{Monty, U6};
use super::wide::W;
use super::wire::parse_public_key;

/// Bytes of the salt (`2λ` bits at level I).
pub const fn prism4d_salt_bytes<L: HdLevel>() -> usize {
    (2 * L::LAMBDA / 8) as usize
}

/// Bytes of the tag (`λ` bits).
pub const fn prism4d_tag_bytes<L: HdLevel>() -> usize {
    (L::LAMBDA / 8) as usize
}

/// Bytes of one transmitted scalar, `⌈r/8⌉`.
pub const fn prism4d_scalar_bytes<L: HdLevel>() -> usize {
    (L::R as usize).div_ceil(8)
}

/// Bytes of a signature.
pub const fn prism4d_sig_bytes<L: HdLevel>() -> usize {
    L::FP2_BYTES
        + 2
        + 3 * prism4d_scalar_bytes::<L>()
        + prism4d_salt_bytes::<L>()
        + prism4d_tag_bytes::<L>()
}

/// Bits of each half of the digest: `a_1 = 2 h_1 + 1`, `a_2 = 2 h_2`.
pub const fn prism4d_half_bits<L: HdLevel>() -> u32 {
    L::E_EMBED / 2 - 2
}

/// The largest tag of the implemented levels.
pub const MAX_TAG_BYTES: usize = 32;

/// What the hash gives for one salt.
#[derive(Clone, Copy, Debug)]
pub struct Prism4dDigest {
    /// `a_1`, odd, below `2^(e/2 − 1)`.
    pub a1: W,
    /// `a_2`, even, below `2^(e/2 − 1)`.
    pub a2: W,
    /// `q = 2^e − a_1^2 − a_2^2`.
    pub q: U6,
    /// The tag, `λ/8` bytes.
    pub tag: [u8; MAX_TAG_BYTES],
}

/// `SHAKE256("PRISM4D-hsq-v0" || pk || msg || salt)`: the two halves and
/// the tag. No membership test.
pub fn prism4d_hash<L: HdLevel>(pk: &[u8], msg: &[u8], salt: &[u8]) -> Prism4dDigest {
    let mut hasher = Shake256::default();
    hasher.update(b"PRISM4D-hsq-v0");
    hasher.update(pk);
    hasher.update(msg);
    hasher.update(salt);
    let mut xof = hasher.finalize_xof();
    let hb = prism4d_half_bits::<L>();
    let nbytes = (hb as usize).div_ceil(8);
    let mut half = || {
        let mut buf = [0u8; 24];
        xof.read(&mut buf[..nbytes]);
        W::from_le_bytes(&buf) & W::mask(hb)
    };
    let h1 = half();
    let h2 = half();
    let a1 = h1.wrapping_add(h1).wrapping_add(W::ONE);
    let a2 = h2.wrapping_add(h2);
    let mut tag = [0u8; MAX_TAG_BYTES];
    xof.read(&mut tag[..prism4d_tag_bytes::<L>()]);
    let (a1u, a2u) = (U6::from_w(&a1), U6::from_w(&a2));
    let sum = a1u.wrapping_mul(&a1u).wrapping_add(&a2u.wrapping_mul(&a2u));
    let q = U6::pow2(L::E_EMBED).wrapping_sub(&sum);
    Prism4dDigest { a1, a2, q, tag }
}

/// Whether `q` (odd, above `173^2`) is a probable prime: trial division
/// by the first forty primes, then `rounds` Miller-Rabin rounds with bases
/// in `[2, q − 2]` derived from `SHAKE256("PRISM4D-mr-v0" || q)`. Variable
/// time; `q` is public.
pub fn prism4d_is_prime(q: &U6, rounds: u32) -> bool {
    if !q.is_odd() || q.bits() < 16 {
        return false;
    }
    for &b in MR_BASES.iter() {
        if q.rem_u64(b) == 0 {
            return false;
        }
    }
    let nm1 = q.wrapping_sub(&U6::ONE);
    let s = nm1.trailing_zeros();
    let d = nm1.shr(s);
    let mt = Monty::new(q);
    let one = mt.to(&U6::ONE);
    let minus_one = q.wrapping_sub(&one);
    let span = q.wrapping_sub(&U6::from_u64(3)); // bases 2 + (x mod (q − 3))
    let mut hasher = Shake256::default();
    hasher.update(b"PRISM4D-mr-v0");
    hasher.update(&q.to_le_bytes());
    let mut xof = hasher.finalize_xof();
    'rounds: for _ in 0..rounds {
        let mut buf = [0u8; 48];
        // 64 bits more than q has, so the reduction is close to uniform
        let take = (q.bits() as usize + 64).div_ceil(8).min(48);
        xof.read(&mut buf[..take]);
        let base = U6::from_le_bytes(&buf)
            .div_rem(&span)
            .1
            .wrapping_add(&U6::from_u64(2));
        let mut x = mt.pow(&mt.to(&base), &d);
        if x == one || x == minus_one {
            continue;
        }
        for _ in 1..s {
            x = mt.mul(&x, &x);
            if x == minus_one {
                continue 'rounds;
            }
            if x == one {
                return false;
            }
        }
        return false;
    }
    true
}

/// Whether a digest is accepted: `a_2` not zero with `v_2(a_2)` in the
/// gluing's range, and `q` a probable prime by `λ` rounds.
pub fn prism4d_member<L: HdLevel>(d: &Prism4dDigest) -> bool {
    !d.a2.is_zero()
        && d.a2.trailing_zeros() as usize <= MAX_GLUING_M
        && prism4d_is_prime(&d.q, L::LAMBDA)
}

/// A decoded signature.
#[derive(Clone, Debug)]
pub struct Prism4dSignature<'a, L: HdLevel> {
    pub a_sig: Fp2<L>,
    pub hint_p: u32,
    pub hint_q: u32,
    pub a: W,
    pub b: W,
    pub c_or_d: W,
    pub salt: &'a [u8],
    pub tag: &'a [u8],
}

/// Whether the transmitted scalars are the normalized one of the four
/// matrices `u M` with `u^2 = 1 (mod 2^r)`, that is `u = ±1` and
/// `u = ±(1 + 2^(r−1))`: the first odd one of `a`, `b` is below
/// `2^(r−2)`. The chain accepts all four (it does not see the top bit of
/// the action; found by D. Ray's bit-flip test), and exactly one of the
/// four pivots `±p`, `±p + 2^(r−1)` is below `2^(r−2)`.
pub fn prism4d_sign_normalized<L: HdLevel>(a: W, b: W) -> bool {
    let pivot = if a.is_odd() { a } else { b };
    pivot.is_odd() && !pivot.bit(L::R as usize - 1) && !pivot.bit(L::R as usize - 2)
}

/// Encode a signature; `None` if `out` is short, a hint exceeds a byte, a
/// scalar is not below `2^r` or the matrix is not normalized.
#[allow(clippy::too_many_arguments)]
pub fn prism4d_encode<L: HdLevel>(
    a_sig: &Fp2<L>,
    hint_p: u32,
    hint_q: u32,
    a: W,
    b: W,
    c_or_d: W,
    salt: &[u8],
    tag: &[u8],
    out: &mut [u8],
) -> Option<usize> {
    let n = prism4d_sig_bytes::<L>();
    let sb = prism4d_scalar_bytes::<L>();
    if out.len() < n
        || hint_p > 255
        || hint_q > 255
        || salt.len() != prism4d_salt_bytes::<L>()
        || tag.len() != prism4d_tag_bytes::<L>()
        || !prism4d_sign_normalized::<L>(a, b)
    {
        return None;
    }
    let mut pos = 0;
    out[..L::FP2_BYTES].copy_from_slice(a_sig.encode().as_ref());
    pos += L::FP2_BYTES;
    out[pos] = hint_p as u8;
    out[pos + 1] = hint_q as u8;
    pos += 2;
    for s in [a, b, c_or_d] {
        if s.bits() > L::R {
            return None;
        }
        out[pos..pos + sb].copy_from_slice(&s.to_le_bytes()[..sb]);
        pos += sb;
    }
    out[pos..pos + salt.len()].copy_from_slice(salt);
    pos += salt.len();
    out[pos..pos + tag.len()].copy_from_slice(tag);
    Some(n)
}

/// Decode a signature (strict).
pub fn prism4d_decode<L: HdLevel>(bytes: &[u8]) -> Result<Prism4dSignature<'_, L>, HdReject> {
    if bytes.len() != prism4d_sig_bytes::<L>() {
        return Err(HdReject::MalformedInput);
    }
    let sb = prism4d_scalar_bytes::<L>();
    let a_sig = Fp2::<L>::decode(&bytes[..L::FP2_BYTES]).ok_or(HdReject::MalformedInput)?;
    let mut pos = L::FP2_BYTES;
    let (hint_p, hint_q) = (bytes[pos] as u32, bytes[pos + 1] as u32);
    pos += 2;
    let mut scalars = [W::ZERO; 3];
    for s in scalars.iter_mut() {
        let mut buf = [0u8; 24];
        buf[..sb].copy_from_slice(&bytes[pos..pos + sb]);
        *s = W::from_le_bytes(&buf);
        if s.bits() > L::R {
            return Err(HdReject::MalformedInput);
        }
        pos += sb;
    }
    let [a, b, c_or_d] = scalars;
    if !prism4d_sign_normalized::<L>(a, b) {
        return Err(HdReject::MalformedInput);
    }
    let salt = &bytes[pos..pos + prism4d_salt_bytes::<L>()];
    pos += salt.len();
    let tag = &bytes[pos..];
    Ok(Prism4dSignature {
        a_sig,
        hint_p,
        hint_q,
        a,
        b,
        c_or_d,
        salt,
        tag,
    })
}

/// Verify a signature from bytes under a compact public key.
pub fn prism4d_verify_bytes<L: HdLevel>(
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
    opts: &HdVerifyOptions,
) -> Result<(), HdReject> {
    verify_bytes::<L>(pk, msg, sig, opts, true)
}

/// [`prism4d_verify_bytes`] without the canonical-model and `j` rules.
/// Measurement only: it counts the encodings those rules remove. Not a
/// verifier.
pub fn prism4d_verify_bytes_any_model<L: HdLevel>(
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
    opts: &HdVerifyOptions,
) -> Result<(), HdReject> {
    verify_bytes::<L>(pk, msg, sig, opts, false)
}

fn verify_bytes<L: HdLevel>(
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
    opts: &HdVerifyOptions,
    strict_model: bool,
) -> Result<(), HdReject> {
    if pk.len() != pk_wire_bytes::<L>() {
        return Err(HdReject::MalformedInput);
    }
    let key = parse_public_key::<L>(pk)?;
    let s = prism4d_decode::<L>(sig)?;
    let d = prism4d_hash::<L>(pk, msg, s.salt);
    // the tag (public data; the comparison need not be constant time)
    if d.tag[..s.tag.len()] != *s.tag {
        return Err(HdReject::ChallengeMismatch);
    }
    if !prism4d_member::<L>(&d) {
        return Err(HdReject::DegreeNotGood);
    }
    let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
    inp.strict_model = strict_model;
    prism4d_check::<L>(&inp, opts)
}

/// The chain's input from a decoded key, a decoded signature and its digest.
pub fn prism4d_input<L: HdLevel>(
    a_vk: &Fp2<L>,
    hint_vk_p: u32,
    hint_vk_q: u32,
    s: &Prism4dSignature<'_, L>,
    d: &Prism4dDigest,
) -> Prism4dInput<L> {
    Prism4dInput {
        a_vk: a_vk.clone(),
        hint_vk_p,
        hint_vk_q,
        a_sig: s.a_sig.clone(),
        hint_sig_p: s.hint_p,
        hint_sig_q: s.hint_q,
        resp_a: s.a,
        resp_b: s.b,
        resp_c_or_d: s.c_or_d,
        a1: d.a1,
        a2: d.a2,
        q: d.q,
        strict_model: true,
    }
}
