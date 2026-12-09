//! PRISM-4D: which perturbations of the two top bits of the transmitted
//! scalars does the bare chain accept? Every (a, b, c_or_d) + 2^(r-2) (i, j, k)
//! with i, j, k in 0..4. Feature `prism4d`.
#![cfg(feature = "prism4d")]

use sqisign_rs::compact::{compact_keygen, compact_public_key_bytes, compact_public_key_to_bytes};
use sqisign_rs::mp::ShakeRng;
use sqisign_rs::prism4d::prism4d_sign;
use sqisign_rs::sqisign::level1;
use sqisign_verify::hd::prism4d::*;
use sqisign_verify::hd::{
    parse_public_key, prism4d_check, HalfChains, HdLevel, HdVerifyOptions, KernelPoints, W,
};
use sqisign_verify::P324_3 as P;

const N1: usize = sqisign_rs::precomp::p324_3::IBZ_NLIMBS;

#[test]
fn top_two_bits() {
    let params = level1();
    let r = <P as HdLevel>::R;
    let mask = W::mask(r);
    let quarter = W::mask(r - 1).wrapping_sub(W::mask(r - 2)); // 2^(r-2)
    let add = |x: W, i: u32| {
        let mut y = x;
        for _ in 0..i {
            y = y.wrapping_add(quarter) & mask;
        }
        y
    };
    let modes = [
        HdVerifyOptions {
            kernel_points: KernelPoints::TwoWithImageCheck,
            half_chains: HalfChains::One,
            light: false,
            skip_primality: false,
        },
        HdVerifyOptions {
            kernel_points: KernelPoints::Four,
            half_chains: HalfChains::Two,
            light: false,
            skip_primality: false,
        },
    ];
    let count: usize = std::env::var("PRISM4D_COUNT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(6);
    for n in 0..count {
        let label = format!("topbits {n}");
        let mut rng = ShakeRng::new(label.as_bytes(), b"tst");
        let (pk, sk) = compact_keygen::<P, N1>(&params, &mut rng).expect("keygen");
        let mut pkb = vec![0u8; compact_public_key_bytes::<P>()];
        compact_public_key_to_bytes(&pk, &mut pkb).unwrap();
        let msg = b"top bits";
        let mut sig = vec![0u8; prism4d_sig_bytes::<P>()];
        prism4d_sign::<P, N1>(&params, &pk, &sk, msg, &mut rng, &mut sig).expect("sign");
        let key = parse_public_key::<P>(&pkb).unwrap();
        let s = prism4d_decode::<P>(&sig).unwrap();
        let d = prism4d_hash::<P>(&pkb, msg, s.salt);
        let par = |x: W| x.low_u64() & 1;
        let mut accepted = [Vec::new(), Vec::new()];
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
                    inp.resp_a = add(s.a, i);
                    inp.resp_b = add(s.b, j);
                    inp.resp_c_or_d = add(s.c_or_d, k);
                    for (m, o) in modes.iter().enumerate() {
                        if prism4d_check::<P>(&inp, o).is_ok() {
                            accepted[m].push((i, j, k));
                        }
                    }
                }
            }
        }
        // the scaling by 1 + 2^(r-1) adds 2^(r-1) to the odd scalars: (2 a, 2 b, 2 c) mod 2 parities
        let scaling = (
            2 * par(s.a) as u32,
            2 * par(s.b) as u32,
            2 * par(s.c_or_d) as u32,
        );
        eprintln!(
            "signature {n}: parities (a, b, c_or_d) = ({}, {}, {}), v2(a2) = {}; accepted of 64: one half/two points {:?}; two halves/four points {:?}; the scaling is {:?}",
            par(s.a), par(s.b), par(s.c_or_d), d.a2.trailing_zeros(), accepted[0], accepted[1], scaling
        );
        for acc in accepted.iter() {
            assert_eq!(
                acc,
                &vec![(0, 0, 0), scaling]
                    .into_iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
            );
        }
    }
}
