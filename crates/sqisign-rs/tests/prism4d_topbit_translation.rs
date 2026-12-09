//! PRISM-4D: what a change of the top bit of the action does to the middle
//! theta null point. Prediction: with tau'(R) = tau(R) + 2^(r-1) (p11 tau(R) + p12 tau(S))
//! and tau'(S) = tau(S) + 2^(r-1) (p21 tau(R) + p22 tau(S)), p11 = p22 (mod 2), the
//! null point N' of the perturbed chain is N with its index translated,
//! N'_i ~ N_{i xor d}, d = 5 p12 + 10 p21 (bits (p12, p21, p12, p21)).
//! Feature `prism4d`.
#![cfg(feature = "prism4d")]

use sqisign_rs::compact::{compact_keygen, compact_public_key_bytes, compact_public_key_to_bytes};
use sqisign_rs::mp::ShakeRng;
use sqisign_rs::prism4d::prism4d_sign;
use sqisign_rs::sqisign::level1;
use sqisign_verify::hd::prism4d::*;
use sqisign_verify::hd::{
    parse_public_key, prism4d_check, prism4d_middle_null, HalfChains, HdLevel, HdVerifyOptions,
    KernelPoints, ThetaPointDim4, W,
};
use sqisign_verify::P324_3 as P;

const N1: usize = sqisign_rs::precomp::p324_3::IBZ_NLIMBS;

/// The XOR masks d for which a ~ (b translated by d), projectively.
fn translations(a: &ThetaPointDim4<P>, b: &ThetaPointDim4<P>) -> Vec<usize> {
    let (a, b) = (a.coords(), b.coords());
    (0..16)
        .filter(|&d| {
            // a_i * b_{0^d} == a_0 * b_{i^d} for all i, and not all zero
            (0..16).all(|i| bool::from(a[i].mul(&b[d]).ct_equal(&a[0].mul(&b[i ^ d]))))
                && !bool::from(b[d].ct_is_zero())
        })
        .collect()
}

#[test]
fn top_bit_translates_the_null_point() {
    let params = level1();
    let r = <P as HdLevel>::R;
    let top = W::mask(r).wrapping_sub(W::mask(r - 1));
    let flip = |x: W, yes: bool| {
        if yes {
            if x.bit(r as usize - 1) {
                x & W::mask(r - 1)
            } else {
                x.wrapping_add(top)
            }
        } else {
            x
        }
    };
    let opts = HdVerifyOptions {
        kernel_points: KernelPoints::Four,
        half_chains: HalfChains::One,
        light: false,
            skip_primality: false,
    };
    let count: usize = std::env::var("PRISM4D_COUNT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(6);
    for n in 0..count {
        let label = format!("translation {n}");
        let mut rng = ShakeRng::new(label.as_bytes(), b"tst");
        let (pk, sk) = compact_keygen::<P, N1>(&params, &mut rng).expect("keygen");
        let mut pkb = vec![0u8; compact_public_key_bytes::<P>()];
        compact_public_key_to_bytes(&pk, &mut pkb).unwrap();
        let msg = b"translation";
        let mut sig = vec![0u8; prism4d_sig_bytes::<P>()];
        prism4d_sign::<P, N1>(&params, &pk, &sk, msg, &mut rng, &mut sig).expect("sign");
        let key = parse_public_key::<P>(&pkb).unwrap();
        let s = prism4d_decode::<P>(&sig).unwrap();
        let dg = prism4d_hash::<P>(&pkb, msg, s.salt);
        let base = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &dg);
        let n0 = prism4d_middle_null::<P>(&base, &opts).expect("honest chain");
        // parities of the full matrix (a b; c d), det odd
        let (pa, pb) = (s.a.is_odd(), s.b.is_odd());
        let (pc, pd) = if pa {
            (s.c_or_d.is_odd(), !(pb && s.c_or_d.is_odd()))
        } else {
            (true, s.c_or_d.is_odd())
        };
        let mut line = format!(
            "signature {n}: parities a b c d = {} {} {} {}, v2(a2) = {};",
            pa as u8,
            pb as u8,
            pc as u8,
            pd as u8,
            dg.a2.trailing_zeros()
        );
        for p11 in [false, true] {
            for p12 in [false, true] {
                for p21 in [false, true] {
                    // rows: tau(R) = (a, b), tau(S) = (c, d)
                    let da = (p11 && pa) ^ (p12 && pc);
                    let db = (p11 && pb) ^ (p12 && pd);
                    let dc = (p21 && pa) ^ (p11 && pc);
                    let dd = (p21 && pb) ^ (p11 && pd);
                    let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &dg);
                    inp.resp_a = flip(s.a, da);
                    inp.resp_b = flip(s.b, db);
                    inp.resp_c_or_d = flip(s.c_or_d, if pa { dc } else { dd });
                    let accepted = prism4d_check::<P>(&inp, &opts).is_ok();
                    let found =
                        prism4d_middle_null::<P>(&inp, &opts).map(|n1| translations(&n1, &n0));
                    let predicted = 5 * (p12 as usize) + 10 * (p21 as usize);
                    line += &format!(
                        " ({},{},{}): d = {:?}{}",
                        p11 as u8,
                        p12 as u8,
                        p21 as u8,
                        found,
                        if accepted { " ok" } else { "" }
                    );
                    assert_eq!(found, Some(vec![predicted]), "{line}");
                    assert_eq!(accepted, predicted == 0, "{line}");
                }
            }
        }
        eprintln!("{line}");
    }
}
