//! PRISM-4D (exploration): round trip and negatives at levels I, III and V.
//! Feature `prism4d`.
#![cfg(feature = "prism4d")]

use sqisign_rs::compact::{compact_keygen, compact_public_key_bytes, compact_public_key_to_bytes};
use sqisign_rs::mp::ShakeRng;
use sqisign_rs::prism4d::{prism4d_sign, prism4d_sign_on_model};
use sqisign_rs::sqisign::{level1, level3, level5, Params};
use sqisign_verify::hd::prism4d::*;
use sqisign_verify::hd::{
    parse_public_key, prism4d_check, HalfChains, HdLevel, HdVerifyOptions, KernelPoints, W,
};
use sqisign_verify::{P324_3, P500_27, P664_17};

const N1: usize = sqisign_rs::precomp::p324_3::IBZ_NLIMBS;
const N3: usize = sqisign_rs::precomp::p500_27::IBZ_NLIMBS;
const N5: usize = sqisign_rs::precomp::p664_17::IBZ_NLIMBS;

const MODES: [(&str, HdVerifyOptions); 6] = [
    (
        "four, two halves",
        HdVerifyOptions {
            kernel_points: KernelPoints::Four,
            half_chains: HalfChains::Two,
            light: false,
            skip_primality: false,
        },
    ),
    (
        "two+check, two halves",
        HdVerifyOptions {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::Two,
            light: false,
            skip_primality: false,
        },
    ),
    (
        "four, one half",
        HdVerifyOptions {
            kernel_points: KernelPoints::Four,
            half_chains: HalfChains::One,
            light: false,
            skip_primality: false,
        },
    ),
    (
        "two+check, one half",
        HdVerifyOptions {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::One,
            light: false,
            skip_primality: false,
        },
    ),
    (
        "two+check, one half, light",
        HdVerifyOptions {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::One,
            light: true,
            skip_primality: false,
        },
    ),
    (
        "two+check, two halves, light",
        HdVerifyOptions {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::Two,
            light: true,
            skip_primality: false,
        },
    ),
];

fn round_trip_and_negatives<L: HdLevel, const N: usize>(params: &Params<N>, name: &str) {
    let count: usize = std::env::var("PRISM4D_COUNT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let (mut cand, mut trans) = (0u32, 0u32);
    let sig_len = prism4d_sig_bytes::<L>();
    let sb = prism4d_scalar_bytes::<L>();
    let scalars_at = L::FP2_BYTES + 2;
    let salt_at = scalars_at + 3 * sb;
    let tag_at = salt_at + prism4d_salt_bytes::<L>();
    for i in 0..count {
        let label = format!("prism4d {name} {i}");
        let mut rng = ShakeRng::new(label.as_bytes(), b"tst");
        let (pk, sk) = compact_keygen::<L, N>(params, &mut rng).expect("keygen");
        let mut pkb = vec![0u8; compact_public_key_bytes::<L>()];
        compact_public_key_to_bytes(&pk, &mut pkb).unwrap();
        let (pk2, _) = compact_keygen::<L, N>(params, &mut rng).expect("keygen 2");
        let mut pkb2 = vec![0u8; compact_public_key_bytes::<L>()];
        compact_public_key_to_bytes(&pk2, &mut pkb2).unwrap();
        for j in 0..2 {
            let msg = format!("message {i} {j}").into_bytes();
            let mut sig = vec![0u8; sig_len];
            let sign_label = format!("prism4d sign {name} {i} {j}");
            let mut rng = ShakeRng::new(sign_label.as_bytes(), b"tst");
            let (n, st) =
                prism4d_sign::<L, N>(params, &pk, &sk, &msg, &mut rng, &mut sig).expect("sign");
            assert_eq!(n, sig_len);
            cand += st.candidates;
            trans += st.translations;
            for (mode, opts) in MODES.iter() {
                assert_eq!(
                    prism4d_verify_bytes::<L>(&pkb, &msg, &sig, opts),
                    Ok(()),
                    "{name}: {mode}, key {i}, message {j}"
                );
            }
            let opts = &MODES[3].1;

            // the same isogeny on each of the six Montgomery models of E_sig:
            // all are accepted without the canonical-model rule, one with it
            let (mut any, mut strict) = (0, 0);
            for k in 0..6 {
                let mut r = ShakeRng::new(sign_label.as_bytes(), b"tst");
                let mut alt = vec![0u8; sig_len];
                prism4d_sign_on_model::<L, N>(params, &pk, &sk, &msg, &mut r, &mut alt, Some(k))
                    .expect("sign on a model");
                assert_eq!(alt[salt_at..], sig[salt_at..], "the same salt and tag");
                if prism4d_verify_bytes_any_model::<L>(&pkb, &msg, &alt, opts).is_ok() {
                    any += 1;
                }
                if prism4d_verify_bytes::<L>(&pkb, &msg, &alt, opts).is_ok() {
                    strict += 1;
                    assert_eq!(alt, sig, "the accepted model is the signer's");
                }
            }
            assert_eq!(
                (any, strict),
                (6, 1),
                "{name}: models accepted without and with the rule"
            );

            assert!(
                prism4d_verify_bytes::<L>(&pkb, b"another", &sig, opts).is_err(),
                "wrong message"
            );
            assert!(
                prism4d_verify_bytes::<L>(&pkb2, &msg, &sig, opts).is_err(),
                "wrong key"
            );
            assert!(
                prism4d_verify_bytes::<L>(&pkb, &msg, &sig[..sig_len - 1], opts).is_err(),
                "short"
            );

            // the chain under the squares of another salt (the tag bypassed)
            let key = parse_public_key::<L>(&pkb).unwrap();
            let s = prism4d_decode::<L>(&sig).unwrap();
            let good = prism4d_hash::<L>(&pkb, &msg, s.salt);
            let mut ctr = 0u32;
            let other = loop {
                let d = prism4d_hash::<L>(&pkb, &msg, &ctr.to_le_bytes());
                if prism4d_member::<L>(&d) {
                    break d;
                }
                ctr += 1;
            };
            assert_ne!(other.q, good.q);
            let inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &other);
            assert!(prism4d_check::<L>(&inp, opts).is_err(), "another degree");
            let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &good);
            assert_eq!(prism4d_check::<L>(&inp, opts), Ok(()));
            inp.q = other.q;
            assert!(
                prism4d_check::<L>(&inp, opts).is_err(),
                "q not matching the squares"
            );

            let mask = sqisign_verify::hd::W::mask(L::R);
            // the four scalings u M with u^2 = 1 (mod 2^r): the bare chain
            // accepts all of them, the decoder exactly one (the signer's)
            {
                let top = W::mask(L::R).wrapping_sub(W::mask(L::R - 1));
                let scale = |x: W, by_c: bool, negate: bool| -> W {
                    let y = if by_c && x.is_odd() {
                        if x.bit(L::R as usize - 1) {
                            x & W::mask(L::R - 1)
                        } else {
                            x.wrapping_add(top)
                        }
                    } else {
                        x
                    };
                    if negate {
                        y.wrapping_neg() & mask
                    } else {
                        y
                    }
                };
                let mut from_bytes = 0;
                for (by_c, negate) in [(false, false), (false, true), (true, false), (true, true)] {
                    let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &good);
                    inp.resp_a = scale(s.a, by_c, negate);
                    inp.resp_b = scale(s.b, by_c, negate);
                    inp.resp_c_or_d = scale(s.c_or_d, by_c, negate);
                    for (mode, o) in MODES.iter() {
                        assert_eq!(
                            prism4d_check::<L>(&inp, o),
                            Ok(()),
                            "{name}: scaling ({by_c}, {negate}) on the bare chain, {mode}"
                        );
                    }
                    let mut t = sig.clone();
                    for (k, w) in [inp.resp_a, inp.resp_b, inp.resp_c_or_d].iter().enumerate() {
                        t[scalars_at + k * sb..scalars_at + (k + 1) * sb]
                            .copy_from_slice(&w.to_le_bytes()[..sb]);
                    }
                    if prism4d_verify_bytes::<L>(&pkb, &msg, &t, opts).is_ok() {
                        from_bytes += 1;
                        assert_eq!(t, sig, "the accepted scaling is the signer's");
                    }
                }
                assert_eq!(from_bytes, 1, "{name}: scalings accepted from bytes");
            }

            // every bit of the three scalars, flipped alone
            for bit in 0..3 * 8 * sb {
                let mut t = sig.clone();
                t[scalars_at + bit / 8] ^= 1 << (bit % 8);
                assert!(
                    prism4d_verify_bytes::<L>(&pkb, &msg, &t, opts).is_err(),
                    "{name}: scalar bit {bit} flipped"
                );
            }

            // every field: one flipped bit
            for (what, byte) in [
                ("A_sig", 3usize),
                ("hint", L::FP2_BYTES),
                ("a", scalars_at + 1),
                ("b", scalars_at + sb + 1),
                ("c_or_d", scalars_at + 2 * sb + 1),
                ("salt", salt_at + 1),
                ("tag", tag_at + 1),
            ] {
                let mut t = sig.clone();
                t[byte] ^= 2;
                assert!(
                    prism4d_verify_bytes::<L>(&pkb, &msg, &t, opts).is_err(),
                    "tampered {what}"
                );
            }
        }
    }
    eprintln!(
        "{name}: e = {}, r = {}, signatures {}, candidates per signature {:.1}, translations per signature {:.2}, {} bytes",
        L::E_EMBED,
        L::R,
        2 * count,
        cand as f64 / (2 * count) as f64,
        trans as f64 / (2 * count) as f64,
        sig_len
    );
}

#[test]
fn level_1() {
    round_trip_and_negatives::<P324_3, N1>(&level1(), "level I");
}

#[test]
fn level_3() {
    round_trip_and_negatives::<P500_27, N3>(&level3(), "level III");
}

#[test]
fn level_5() {
    round_trip_and_negatives::<P664_17, N5>(&level5(), "level V");
}
