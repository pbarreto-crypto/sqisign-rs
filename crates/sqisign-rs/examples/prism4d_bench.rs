//! One-session timing of PRISM-4D (feature `prism4d`) or of the compact
//! format (feature `compact` alone), next to SQIsign round 3 as the
//! control, at level I. Megacycles by `rdtsc`, medians and means.
//!
//!   cargo run --release -p sqisign-rs --features prism4d --example prism4d_bench -- 200
//!   cargo run --release -p sqisign-rs --features compact --example prism4d_bench -- 200
use signature::RandomizedSigner;
use sqisign_rs::compact::{compact_keygen, compact_public_key_bytes, compact_public_key_to_bytes};
use sqisign_rs::mp::ShakeRng;
use sqisign_rs::sqisign::{level1, level3, level5};
use sqisign_rs::{generate, Level1, Level3, Level5, PublicKey, Signature, SigningKey};
use sqisign_verify::hd::{HalfChains, HdVerifyOptions, KernelPoints};
use sqisign_verify::{P324_3, P500_27, P664_17};

fn tsc() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}

struct Det(ShakeRng);
impl rand_core::RngCore for Det {
    fn next_u32(&mut self) -> u32 {
        let mut b = [0u8; 4];
        self.fill_bytes(&mut b);
        u32::from_le_bytes(b)
    }
    fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        use sqisign_verify::rng::Rng;
        assert!(self.0.fill(dest));
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand_core::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}
impl rand_core::CryptoRng for Det {}

fn report(name: &str, v: &mut Vec<u64>) {
    v.sort();
    let mean = v.iter().sum::<u64>() as f64 / v.len() as f64 / 1e6;
    println!(
        "{name:<46} median {:>7.1}  mean {:>7.1}  min {:>7.1}  max {:>7.1}  (n = {})",
        v[v.len() / 2] as f64 / 1e6,
        mean,
        v[0] as f64 / 1e6,
        v[v.len() - 1] as f64 / 1e6,
        v.len()
    );
}

const ONE_TWO: HdVerifyOptions = HdVerifyOptions {
    kernel_points: KernelPoints::TwoWithImageCheck,
    half_chains: HalfChains::One,
    light: false,
            skip_primality: false,
};
const ONE_TWO_LIGHT: HdVerifyOptions = HdVerifyOptions {
    kernel_points: KernelPoints::TwoWithImageCheck,
    half_chains: HalfChains::One,
    light: true,
    skip_primality: false,
};
const TWO_FOUR: HdVerifyOptions = HdVerifyOptions {
    kernel_points: KernelPoints::Four,
    half_chains: HalfChains::Two,
    light: false,
            skip_primality: false,
};

macro_rules! bench_level {
    ($name:expr, $P:ty, $modname:ident, $params:expr, $Level:ty, $count:expr) => {{
    type P = $P;
    const N1: usize = sqisign_rs::precomp::$modname::IBZ_NLIMBS;
    let count: usize = $count;
    let params = $params;
    println!("--- {} ---", $name);

    // the control: SQIsign round 3, this substrate
    let mut r = Det(ShakeRng::new(b"control", b"bch"));
    let (pk, sk): (PublicKey<$Level>, SigningKey<$Level>) = generate(&mut r);
    let pkb = pk.to_bytes();
    let (mut ts, mut tv) = (Vec::new(), Vec::new());
    for i in 0..count {
        let msg = format!("message {i}").into_bytes();
        let t = tsc();
        let sig = sk.sign(&msg, &mut r).expect("sign");
        ts.push(tsc() - t);
        let sigb = signature::SignatureEncoding::to_bytes(&sig);
        let t = tsc();
        let pk2 = PublicKey::<$Level>::from_bytes(&pkb).unwrap();
        let sig2 = Signature::<$Level>::from_bytes(&sigb).unwrap();
        assert!(pk2.verify(&msg, &sig2).is_ok());
        tv.push(tsc() - t);
    }
    report("SQIsign v3 (dimension 2): sign", &mut ts);
    report("SQIsign v3 (dimension 2): verify from bytes", &mut tv);

    let mut rng = ShakeRng::new(b"bench key", b"bch");
    let (cpk, csk) = compact_keygen::<P, N1>(&params, &mut rng).expect("keygen");
    let mut cpkb = vec![0u8; compact_public_key_bytes::<P>()];
    compact_public_key_to_bytes(&cpk, &mut cpkb).unwrap();

    #[cfg(feature = "prism4d")]
    {
        use sqisign_rs::prism4d::prism4d_sign;
        use sqisign_verify::hd::prism4d::*;
        use sqisign_verify::hd::{parse_public_key, prism4d_check};
        let (mut ts, mut tv1, mut tv2, mut th) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut tv3 = Vec::new();
        let (mut cand, mut trans, mut neg_ok) = (0u64, 0u64, 0usize);
        let mut m_hist = [0usize; 8];
        for i in 0..count {
            let msg = format!("message {i}").into_bytes();
            let mut sig = vec![0u8; prism4d_sig_bytes::<P>()];
            let t = tsc();
            let (_, st) =
                prism4d_sign::<P, N1>(&params, &cpk, &csk, &msg, &mut rng, &mut sig).expect("sign");
            ts.push(tsc() - t);
            cand += st.candidates as u64;
            trans += st.translations as u64;
            let t = tsc();
            assert_eq!(
                prism4d_verify_bytes::<P>(&cpkb, &msg, &sig, &ONE_TWO),
                Ok(()),
                "signature {i}"
            );
            tv1.push(tsc() - t);
            let t = tsc();
            assert_eq!(
                prism4d_verify_bytes::<P>(&cpkb, &msg, &sig, &ONE_TWO_LIGHT),
                Ok(()),
                "signature {i}, light"
            );
            tv3.push(tsc() - t);
            let t = tsc();
            assert_eq!(
                prism4d_verify_bytes::<P>(&cpkb, &msg, &sig, &TWO_FOUR),
                Ok(()),
                "signature {i}"
            );
            tv2.push(tsc() - t);
            // the hash and membership test alone, on the accepted salt
            let s = prism4d_decode::<P>(&sig).unwrap();
            let t = tsc();
            let d = prism4d_hash::<P>(&cpkb, &msg, s.salt);
            assert!(prism4d_member::<P>(&d));
            th.push(tsc() - t);
            m_hist[(d.a2.trailing_zeros() as usize).min(7)] += 1;
            // the negated matrix: what the chain says when the decoder's sign rule is bypassed
            let key = parse_public_key::<P>(&cpkb).unwrap();
            let mut inp = prism4d_input(&key.a_pk, key.hint_pk_p, key.hint_pk_q, &s, &d);
            let mask = sqisign_verify::hd::W::mask(<P as sqisign_verify::hd::HdLevel>::R);
            inp.resp_a = inp.resp_a.wrapping_neg() & mask;
            inp.resp_b = inp.resp_b.wrapping_neg() & mask;
            inp.resp_c_or_d = inp.resp_c_or_d.wrapping_neg() & mask;
            if prism4d_check::<P>(&inp, &ONE_TWO).is_ok() {
                neg_ok += 1;
            }
            let mut neg = sig.clone();
            let sb = prism4d_scalar_bytes::<P>();
            let at = <P as sqisign_verify::hd::HdLevel>::FP2_BYTES + 2;
            for (k, w) in [inp.resp_a, inp.resp_b, inp.resp_c_or_d].iter().enumerate() {
                neg[at + k * sb..at + (k + 1) * sb].copy_from_slice(&w.to_le_bytes()[..sb]);
            }
            assert!(
                prism4d_verify_bytes::<P>(&cpkb, &msg, &neg, &ONE_TWO).is_err(),
                "the decoder rejects the negated matrix"
            );
        }
        report("PRISM-4D: sign", &mut ts);
        report("PRISM-4D: verify, one half-chain, two points", &mut tv1);
        report("PRISM-4D: verify, one half, two points, light", &mut tv3);
        report("PRISM-4D: verify, two half-chains, four points", &mut tv2);
        report("PRISM-4D: hash and primality on the accepted salt", &mut th);
        println!(
            "PRISM-4D: {} bytes; candidates per signature {:.1}; translations per signature {:.3}",
            prism4d_sig_bytes::<P>(),
            cand as f64 / count as f64,
            trans as f64 / count as f64
        );
        println!(
            "PRISM-4D: v2(a2) histogram (1..=7+) {:?}",
            &m_hist[1..]
        );
        println!("PRISM-4D: negated matrix accepted by the bare chain in {neg_ok} of {count}; rejected by the decoder in all");
    }
    #[cfg(not(feature = "prism4d"))]
    {
        use sqisign_rs::compact::{compact_sign, compact_signature_bytes};
        use sqisign_verify::hd::hd_verify_bytes_with;
        let (mut ts, mut tv1, mut tv2) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..count {
            let msg = format!("message {i}").into_bytes();
            let mut sig = vec![0u8; compact_signature_bytes::<P>()];
            let t = tsc();
            compact_sign::<P, N1>(&params, &cpk, &csk, &msg, &mut rng, &mut sig).expect("sign");
            ts.push(tsc() - t);
            let t = tsc();
            assert_eq!(
                hd_verify_bytes_with::<P>(&sig, &cpkb, &msg, &ONE_TWO).0,
                Ok(())
            );
            tv1.push(tsc() - t);
            let t = tsc();
            assert_eq!(
                hd_verify_bytes_with::<P>(&sig, &cpkb, &msg, &TWO_FOUR).0,
                Ok(())
            );
            tv2.push(tsc() - t);
        }
        report("Dim-4 SQIsign (compact): sign", &mut ts);
        report(
            "Dim-4 SQIsign: verify, one half-chain, two points",
            &mut tv1,
        );
        report(
            "Dim-4 SQIsign: verify, two half-chains, four points",
            &mut tv2,
        );
        println!("Dim-4 SQIsign: {} bytes", compact_signature_bytes::<P>());
    }
    }};
}

fn main() {
    let count: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(100);
    let levels = std::env::args().nth(2).unwrap_or_else(|| "1".into());
    if levels.contains('1') {
        bench_level!("level I", P324_3, p324_3, level1(), Level1, count);
    }
    if levels.contains('3') {
        bench_level!("level III", P500_27, p500_27, level3(), Level3, count);
    }
    if levels.contains('5') {
        bench_level!("level V", P664_17, p664_17, level5(), Level5, count);
    }
}
