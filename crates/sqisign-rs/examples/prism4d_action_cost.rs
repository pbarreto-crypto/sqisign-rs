//! PRISM-4D: what the comparison of the third component of the image costs
//! and what it rejects. Verifier with one half-chain and two kernel points,
//! from a parsed signature (hash and primality excluded). Feature `prism4d`.
//!
//!   cargo run --release -p sqisign-rs --features prism4d --example prism4d_action_cost -- 100 135
use sqisign_rs::compact::{compact_keygen, compact_public_key_bytes, compact_public_key_to_bytes};
use sqisign_rs::mp::ShakeRng;
use sqisign_rs::prism4d::prism4d_sign;
use sqisign_rs::sqisign::{level1, level3, level5};
use sqisign_verify::hd::prism4d::*;
use sqisign_verify::hd::{
    parse_public_key, prism4d_check_action, ActionCheck, HdLevel, KernelPoints, W,
};
use sqisign_verify::{P324_3, P500_27, P664_17};

fn tsc() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}

fn median(v: &mut [u64]) -> f64 {
    v.sort();
    v[v.len() / 2] as f64 / 1e6
}

macro_rules! level {
    ($name:expr, $P:ty, $modname:ident, $params:expr, $count:expr) => {{
        type P = $P;
        const N: usize = sqisign_rs::precomp::$modname::IBZ_NLIMBS;
        let params = $params;
        let count: usize = $count;
        let r = <P as HdLevel>::R;
        let mask = W::mask(r);
        let quarter = W::mask(r - 1).wrapping_sub(W::mask(r - 2));
        let add = |x: W, i: u32| {
            let mut y = x;
            for _ in 0..i {
                y = y.wrapping_add(quarter) & mask;
            }
            y
        };
        let mut rng = ShakeRng::new(b"action cost", b"bch");
        let (pk, sk) = compact_keygen::<P, N>(&params, &mut rng).expect("keygen");
        let mut pkb = vec![0u8; compact_public_key_bytes::<P>()];
        compact_public_key_to_bytes(&pk, &mut pkb).unwrap();
        let key = parse_public_key::<P>(&pkb).unwrap();
        let modes = [ActionCheck::None, ActionCheck::OnePoint, ActionCheck::TwoPoints];
        let mut t: [Vec<u64>; 3] = Default::default();
        let mut tl: [Vec<u64>; 3] = Default::default();
        let mut accepted = [0usize; 3];
        let mut perturbed = 0usize;
        let mut was_scaled = 0usize;
        for i in 0..count {
            let msg = format!("message {i}").into_bytes();
            let mut sig = vec![0u8; prism4d_sig_bytes::<P>()];
            prism4d_sign::<P, N>(&params, &pk, &sk, &msg, &mut rng, &mut sig).expect("sign");
            let s = prism4d_decode::<P>(&sig).unwrap();
            let d = prism4d_hash::<P>(&pkb, &msg, s.salt);
            let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
            // The signer sends one of the four scalings of the action; the
            // comparison accepts only the action itself, up to sign. Take
            // whichever of the transmitted matrix and its scaling by
            // 1 + 2^(r-1) that is (exactly one of the two must be).
            let half = W::mask(r).wrapping_sub(W::mask(r - 1));
            let scale = |x: W| if x.is_odd() { x.wrapping_add(half) & mask } else { x };
            let mut scaled = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
            scaled.resp_a = scale(s.a);
            scaled.resp_b = scale(s.b);
            scaled.resp_c_or_d = scale(s.c_or_d);
            let two = KernelPoints::TwoWithImageCheck;
            let plain_ok = prism4d_check_action::<P>(&inp, two, ActionCheck::TwoPoints, false).is_ok();
            let scaled_ok = prism4d_check_action::<P>(&scaled, two, ActionCheck::TwoPoints, false).is_ok();
            assert!(plain_ok != scaled_ok, "signature {i}: exactly one scaling is the action");
            if scaled_ok {
                inp = scaled;
                was_scaled += 1;
            }
            let (ta, tb, tc) = (inp.resp_a, inp.resp_b, inp.resp_c_or_d);
            // interleaved timing of the three modes on the honest signature
            for (k, mode) in modes.iter().enumerate() {
                let t0 = tsc();
                let v = prism4d_check_action::<P>(&inp, KernelPoints::TwoWithImageCheck, *mode, false);
                t[k].push(tsc() - t0);
                assert_eq!(v, Ok(()), "honest signature {i}, {mode:?}");
                let t0 = tsc();
                let v = prism4d_check_action::<P>(&inp, KernelPoints::TwoWithImageCheck, *mode, true);
                tl[k].push(tsc() - t0);
                assert_eq!(v, Ok(()), "honest signature {i}, {mode:?}, light");
            }
            // the 63 changes of the two top bits, on a few signatures
            if i < 4 {
                for a in 0..4 {
                    for b in 0..4 {
                        for c in 0..4 {
                            if (a, b, c) == (0, 0, 0) {
                                continue;
                            }
                            perturbed += 1;
                            let mut p = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
                            p.resp_a = add(ta, a);
                            p.resp_b = add(tb, b);
                            p.resp_c_or_d = add(tc, c);
                            for (k, mode) in modes.iter().enumerate() {
                                if prism4d_check_action::<P>(&p, KernelPoints::TwoWithImageCheck, *mode, true).is_ok() {
                                    accepted[k] += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        let m: Vec<f64> = t.iter_mut().map(|v| median(v)).collect();
        println!(
            "{}: chain and checks, Mcycles (median of {count}): no comparison {:.2}; one point {:.2} (+{:.2}); two points {:.2} (+{:.2})",
            $name, m[0], m[1], m[1] - m[0], m[2], m[2] - m[0]
        );
        let m: Vec<f64> = tl.iter_mut().map(|v| median(v)).collect();
        println!(
            "{}: light, Mcycles (median of {count}): no comparison {:.2}; one point {:.2} (+{:.2}); two points {:.2} (+{:.2})",
            $name, m[0], m[1], m[1] - m[0], m[2], m[2] - m[0]
        );
        println!(
            "{}: of {perturbed} changes of the two top bits, accepted: no comparison {}, one point {}, two points {}",
            $name, accepted[0], accepted[1], accepted[2]
        );
        println!("{}: the signer's canonical matrix was the scaled one in {was_scaled} of {count}", $name);
    }};
}

fn main() {
    let count: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(100);
    let levels = std::env::args().nth(2).unwrap_or_else(|| "1".into());
    if levels.contains('1') {
        level!("level I", P324_3, p324_3, level1(), count);
    }
    if levels.contains('3') {
        level!("level III", P500_27, p500_27, level3(), count);
    }
    if levels.contains('5') {
        level!("level V", P664_17, p664_17, level5(), count);
    }
}
