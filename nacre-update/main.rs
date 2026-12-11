//! Stage C: zero-knowledge proof of the theta-chain operation table, level I.
//! usage: isozk <trace> [blowup_log arity_log final_log queries] [--tests]
mod circuit; mod field; mod zwf; mod piop3z; mod pcs; mod pk; mod piop; mod piop2; mod piop3; mod step; mod table; mod table4; mod gl4; mod rev;
use field::*;
use std::time::Instant;

fn main() {
    if std::env::args().any(|s| s == "--gadget-tests") { run_gadget_tests(); return; }
    let a: Vec<String> = std::env::args().collect();
    if a.get(1).map(|s| s == "--tables").unwrap_or(false) { return run_tables(&a); }
    if a.get(1).map(|s| s == "--build").unwrap_or(false) { return run_build(&a); }
    if a.get(1).map(|s| s == "--chain4").unwrap_or(false) { return run_chain4(&a); }
    if a.get(1).map(|s| s == "--glue4").unwrap_or(false) { return run_glue4(&a); }
    if a.get(1).map(|s| s == "--rev").unwrap_or(false) { return run_rev(&a); }
    if a.get(1).map(|s| s == "--stmt").unwrap_or(false) { return run_stmt(&a); }
    if a.get(1).map(|s| s == "--record").unwrap_or(false) { return run_record(&a); }
    if a.get(1).map(|s| s == "--fbench").unwrap_or(false) { return run_fbench(); }
    // --cred-msg <poseidon2 json> <k>: the mock credential's attribute vector, hex, for e2e_sign "hex:..."
    if a.get(1).map(|s| s == "--cred-msg").unwrap_or(false) {
        let p2 = circuit::load_poseidon2(&a[2]); let k: usize = a[3].parse().unwrap();
        println!("{}", hex::encode(circuit::cred_message(&p2, k))); return;
    }
    // --bsig-msg <poseidon2 json>: the vector (tau_b, c) of the mock blind signature, hex, for e2e_sign "hex:..."
    if a.get(1).map(|s| s == "--bsig-msg").unwrap_or(false) {
        let p2 = circuit::load_poseidon2(&a[2]);
        println!("{}", hex::encode(circuit::bsig_message(&p2))); return;
    }
    let path = a.get(1).expect("usage: isozk <trace> [b a f t] [--tests]");
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let (b, ar, f, t) = (num(2, 3), num(3, 2), num(4, 6), num(5, 43));
    let tests = a.iter().any(|s| s == "--tests");
    let (cols, p) = table::witness(path);
    println!("table: {} rows -> {}, {} columns; rate 1/{}, arity {}, t = {}", p.m, p.n, cols.len(), 1 << b, 1 << ar, t);
    let pcs = pcs::Pcs::new(p.n.trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop::prove(&cols, &p, &pcs, &mut rng, false, true); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop::verify(&pr, &p, &pcs); let tv = t0.elapsed().as_secs_f64();
    println!("proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    // operation + step tables, joint wiring
    let st = step::public_steps(196, &p);
    let sc = step::step_witness(path, &st);
    println!("step table: {} rows -> {}, {} columns, {} with constants", st.ms, st.ns, sc.len(), st.pre.iter().sum::<u64>());
    let t0 = Instant::now(); let pr2 = piop2::prove(&cols, &sc, &p, &st, &pcs, &mut rng, false, true); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop2::verify(&pr2, &p, &st, &pcs); let tv = t0.elapsed().as_secs_f64();
    println!("joint proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr2.size() as f64 / 1024.0, tp, tv);
    if tests {
        let run2 = |sc2: &Vec<Vec<F>>, label: &str, rng: &mut Rng| {
            let pr = piop2::prove(&cols, sc2, &p, &st, &pcs, rng, true, false);
            println!("  {:34} -> {:?}", label, piop2::verify(&pr, &p, &st, &pcs));
        };
        let mut s2 = sc.clone(); s2[step::UU][10] = s2[step::UU][10].add(&one()); run2(&s2, "step U changed", &mut rng);
        let mut s2 = sc.clone(); s2[step::K1][10] = s2[step::K1][10].add(&one()); run2(&s2, "step kernel input not copied", &mut rng);
        let i = (1..st.ms).find(|&i| st.pre[i] == 1).unwrap();
        let mut s2 = sc.clone(); s2[step::VV + 1][i] = s2[step::VV + 1][i].add(&one()); run2(&s2, "V not the inverse of W", &mut rng);
        let mut s2 = sc.clone(); s2[step::PIP][20] = s2[step::PIP][20].add(&one()); run2(&s2, "non-vanishing witness wrong", &mut rng);
    }
    if !tests { return; }
    let run = |c: &Vec<Vec<F>>, label: &str, rng: &mut Rng| {
        let pr = piop::prove(c, &p, &pcs, rng, true, false);
        println!("  {:34} -> {:?}", label, piop::verify(&pr, &p, &pcs));
    };
    let setrow = |c: &mut Vec<Vec<F>>, i: usize, r0: F| {
        let rr: table::Pt = [r0, c[1][i].clone(), c[2][i].clone(), c[3][i].clone()];
        let u: table::Pt = std::array::from_fn(|j| c[20 + j][i].clone());
        let v: table::Pt = std::array::from_fn(|j| c[24 + j][i].clone());
        let s: table::Pt = std::array::from_fn(|j| rr[j].sqr());
        let hs = table::had(&s); let q: table::Pt = std::array::from_fn(|j| hs[j].sqr());
        let r: table::Pt = std::array::from_fn(|j| q[j].mul(&v[j]));
        let hr = table::had(&r); let rp: table::Pt = std::array::from_fn(|j| hr[j].mul(&u[j]));
        for (k, vec) in [rr, s, q, r, rp].iter().enumerate() { for j in 0..4 { c[4 * k + j][i] = vec[j].clone(); } }
    };
    let mut c = cols.clone(); c[16][5] = c[16][5].add(&one()); run(&c, "one output cell changed", &mut rng);
    let mut c = cols.clone(); let x = c[0][5].add(&one()); setrow(&mut c, 5, x); run(&c, "gates hold, input not copied", &mut rng);
    let mut c = cols.clone(); c[20][7] = c[20][7].add(&one()); let x = c[0][7].clone(); setrow(&mut c, 7, x); run(&c, "gates hold, U not the step's", &mut rng);
    let mut p2 = clone(&pr); p2.gr = p2.gr.add(&one()); println!("  {:34} -> {:?}", "changed mask value g(r)", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); p2.ev1[0] = p2.ev1[0].add(&one()); println!("  {:34} -> {:?}", "changed evaluation claim", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); p2.op2.fin[0] = p2.op2.fin[0].add(&one()); println!("  {:34} -> {:?}", "changed final message", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); { let o = &mut p2.op1.ops[1].vals; let k = *o.keys().next().unwrap(); o.get_mut(&k).unwrap()[0] = o[&k][0].add(&one()); }
    println!("  {:34} -> {:?}", "changed folded-layer value", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); { let o = &mut p2.op1.ops[0].salts; let k = *o.keys().next().unwrap(); o.get_mut(&k).unwrap()[0] ^= 1; }
    println!("  {:34} -> {:?}", "changed leaf salt", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); p2.c1.salt[0] ^= 1; println!("  {:34} -> {:?}", "changed Fiat-Shamir salt", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); if let Some(r) = p2.op1.ops[1].root.as_mut() { r.salt[0] ^= 1; }
    println!("  {:34} -> {:?}", "changed folded-layer root salt", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); p2.op1.ood0 = p2.op1.ood0.add(&one()); println!("  {:34} -> {:?}", "changed out-of-domain answer", piop::verify(&p2, &p, &pcs));
    let mut p2 = clone(&pr); if let Some(y) = p2.op2.ops[1].ood.as_mut() { *y = y.add(&one()); }
    println!("  {:34} -> {:?}", "changed layer out-of-domain answer", piop::verify(&p2, &p, &pcs));
}
fn clone(p: &piop::Proof) -> piop::Proof {
    piop::Proof { c1: p.c1.clone(), c2: p.c2.clone(), g: p.g.clone(), rounds: p.rounds.clone(), ev1: p.ev1.clone(), ev2: p.ev2.clone(),
        gr: p.gr.clone(), op1: p.op1.clone(), op2: p.op2.clone(), fs: p.fs.clone() }
}

/// isozk --tables <tables file> [b a f t] [--tests]: the four tables with the gluing.
fn run_tables(a: &[String]) {
    let ctx = context("nonce-0");
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let (b, ar, f, t) = (num(3, 3), num(4, 2), num(5, 6), num(6, 43));
    let (tabs, perm) = piop3::load(&a[2]);
    for x in &tabs { println!("table {}: {} rows -> {}, {} columns, {} wired", x.name, x.m, x.n, x.cols.len(), x.ncell()); }
    let pcs = pcs::Pcs::new(tabs.iter().map(|x| x.n).max().unwrap().trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop3::prove(&tabs, &perm, &pcs, &mut rng, false, true, &ctx); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop3::verify(&pr, &tabs, &perm, &pcs, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s (rate 1/{}, t = {})", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv, 1 << b, t);
    if !a.iter().any(|s| s == "--tests") { return; }
    forge_tests(&tabs, &perm, &pcs, &ctx, &mut rng);
}

/// isozk --build <trace> <poseidon2 json> [tables file to compare] [b a f t]: the circuit
/// generated in Rust; the verifier rebuilds the public part from public data only.
fn run_build(a0: &[String]) {
    // --pk <hex | file.rsp:count>: the verifier derives E_pk and its basis from the key and its hint
    let ip = a0.iter().position(|s| s == "--pk");
    let pk_spec = ip.map(|i| a0.get(i + 1).expect("--pk needs a value").clone());
    let tests = a0.iter().any(|s| s == "--tests");
    // --nonce <text>: the verifier's fresh nonce, bound into the Fiat-Shamir transcript with the statement
    let inn = a0.iter().position(|s| s == "--nonce");
    let nonce = inn.map(|i| a0.get(i + 1).expect("--nonce needs a value").clone()).unwrap_or_else(|| "nonce-0".into());
    let ctx = context(&nonce);
    let tied = a0.iter().any(|s| s == "--tied");
    let im = a0.iter().position(|s| s == "--msg");
    let msg = im.map(|i| a0.get(i + 1).expect("--msg needs a value").clone()).unwrap_or_else(|| "KAT message".into());
    circuit::set_opts(circuit::Opts { msg, tied, tamper: 0 }); let opts0 = circuit::opts();
    let skip = |i: usize| [ip, ip.map(|j| j + 1), im, im.map(|j| j + 1), inn, inn.map(|j| j + 1)].contains(&Some(i));
    let a: Vec<String> = a0.iter().enumerate().filter(|(i, s)| !skip(*i) && *s != "--tests" && *s != "--tied" && *s != "--no-prove" && *s != "--forge").map(|(_, s)| s.clone()).collect();
    if tied { println!("statement: challenge bits tied to the Poseidon2 hash (modified scheme)"); }
    let a = &a[..];
    let tr = circuit::read_trace(&a[2]); let p2 = circuit::load_poseidon2(&a[3]);
    let mut alt: Vec<(String, Vec<F>)> = vec![];
    let kin = match &pk_spec {
        Some(sp) => {
            let pkb = pk::pk_bytes(sp);
            let t0 = Instant::now();
            let Some(k) = pk::ker_in(&pkb) else { println!("public key rejected (coefficient or hint)"); return; };
            println!("verifier: E_pk and its basis from pk and hint ({} bytes, {:.1} ms); equal to the trace's KER_IN: {}",
                     pkb.len(), t0.elapsed().as_secs_f64() * 1e3, k.len() == tr.ker_in.len() && k.iter().zip(&tr.ker_in).all(|(x, y)| eq(x, y)));
            if tests {
                let mut v = vec![];
                for h in 1..=3u8 { let mut b = pkb.clone(); let n = b.len(); b[n - 1] ^= h; v.push((format!("pk hint xor {h}"), b)); }
                let mut b = pkb.clone(); b[0] ^= 1; v.push(("pk coefficient changed".into(), b));
                if let Some((f, n)) = sp.rsplit_once(':') { if let Ok(n) = n.parse::<usize>() {
                    if let Some(b) = pk::try_pk_bytes(&format!("{f}:{}", n + 1)) { v.push((format!("key of entry {}", n + 1), b)); } } }
                for (l, b) in v { match pk::ker_in(&b) { Some(k2) => alt.push((l, k2)), None => println!("  {:34} -> key rejected", l) } }
            }
            k
        }
        None => { println!("warning: no --pk; the verifier takes the pk basis from the trace"); tr.ker_in.clone() }
    };
    let t0 = Instant::now();
    let (tabs, perm, cc) = circuit::build(&tr, &p2, true, Some(&a[2]));
    println!("prover's build: {} PLONK gates, all hold: {}, {} cells ({:.1} s)", cc.gates.len(), cc.check(), perm.len(), t0.elapsed().as_secs_f64());
    let t0 = Instant::now();
    let pv = circuit::public_view(&tr, &kin, tr.gl_lvl.len() - 1);
    let (vt, vperm, _) = circuit::build(&pv, &p2, false, None);
    let same_pub = tabs.iter().zip(&vt).all(|(x, y)| x.n == y.n && x.m == y.m && x.pubcols.len() == y.pubcols.len()
        && x.pubcols.iter().zip(&y.pubcols).all(|(u, v)| u.iter().zip(v).all(|(p, q)| eq(p, q))));
    println!("verifier's build from public data: selectors equal: {}, permutation equal: {} ({:.1} s)", same_pub, perm == vperm, t0.elapsed().as_secs_f64());
    if let Some(f) = a.get(4).filter(|s| !s.parse::<usize>().is_ok()) {
        let (pt, pp) = piop3::load(f);
        let same = pt.iter().zip(&tabs).all(|(x, y)| x.n == y.n && x.m == y.m && x.base == y.base
            && x.cols.iter().chain(x.pubcols.iter()).zip(y.cols.iter().chain(y.pubcols.iter())).all(|(u, v)| u.iter().zip(v).all(|(p, q)| eq(p, q))));
        println!("equal to the Python export: tables {}, permutation {}", same, pp == perm);
    }
    if a0.iter().any(|s| s == "--no-prove") { return; }
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let off = if a.get(4).map(|s| s.parse::<usize>().is_err()).unwrap_or(false) { 5 } else { 4 };
    let (b, ar, f, t) = (num(off, 3), num(off + 1, 2), num(off + 2, 6), num(off + 3, 43));
    let pcs = pcs::Pcs::new(tabs.iter().map(|x| x.n).max().unwrap().trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    let zw = std::env::var("ISOZK_OPEN").map(|v| v == "zw").unwrap_or(false);
    let (mut pb, mut pz): (Option<piop3::Proof>, Option<piop3z::Proof>) = (None, None);
    if zw && std::env::var("ISOZK_ZW_CHECK").is_ok() {
        let n = vt.iter().map(|x| x.n).max().unwrap();
        println!("[hypothesis (P) on the verifier's tables] {:?}; tables (name n m): {}", piop3::zk_padding(&vt),
            vt.iter().map(|x| format!("{} {} {}{}", x.name, x.n, x.m, if x.n == n { "*" } else { "" })).collect::<Vec<_>>().join(", "));
        return;
    }
    if zw {
        let t0 = Instant::now(); let pr = piop3z::prove(&tabs, &perm, &mut rng, std::env::var("ISOZK_LOOKUP_TAMPER").is_ok(), std::env::var("ISOZK_TIMING").is_ok(), &ctx); let tp = t0.elapsed().as_secs_f64();
        let t0 = Instant::now(); let res = piop3z::verify(&pr, &vt, &vperm, &ctx); let tv = t0.elapsed().as_secs_f64();
        let g = piop3z::geometry(&vt);
        println!("[zo0k opening] proof against the verifier's own tables {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
        println!("  of which: zo0k argument {} B; table 2^{} = {} + {} columns of 2^{} (first part {} slots, split at row {}); {} committed short messages, {} B of salts",
            pr.z.len(), g.big, g.n1, g.n2, g.nv, g.s1, g.split, pr.fs.len() / field::SHORT_SALTS, pr.fs.len());
        { let k = pr.fs.len() / field::SHORT_SALTS + 2 + g.params.stages.len() - 1; let q = g.params.stages.iter().map(|s| s.queries).max().unwrap();
          let l = g.params.stages.iter().map(|s| s.domain_size).max().unwrap();
          println!("  hiding bound: k = {} prover moves, q = {} leaves read per word (at most), l = {} leaves per word (at most), log2(2kql) = {:.1} (limit 40)",
              k, q, l, ((2 * k * q * l) as f64).log2()); }
        if a0.iter().any(|s| s == "--forge") {
            if !circuit::path_mode() { println!("  (--forge on the zo0k opening is implemented for the path version only)"); }
            else {
                // a prover that patches every round polynomial so that the sumcheck passes, on tables with one cell
                // changed: three constrained cells sampled at random in every table with rows
                for ti in 0..tabs.len() { if tabs[ti].m == 0 { continue; } let mut n = 0; let mut tries = 0;
                    while n < 3 && tries < 1000 { tries += 1;
                        let col = rnd(&mut rng, tabs[ti].cols.len()); let row = rnd(&mut rng, tabs[ti].m);
                        let st = cell_status(&tabs, &perm, ti, col, row);
                        if st == "unconstrained" { continue; }
                        let mut t2 = tabs.clone(); t2[ti].cols[col][row] = t2[ti].cols[col][row].add(&one());
                        let p2 = piop3z::prove(&t2, &perm, &mut rng, true, false, &ctx);
                        println!("  forged, one cell changed [{}:{col}:{row}, {st}] -> {:?}", tabs[ti].name, piop3z::verify(&p2, &vt, &vperm, &ctx).map(|_| "ACCEPT"));
                        n += 1; } }
            }
        }
        if tests {
            let chk = |p: &piop3z::Proof, l: &str| println!("  {:34} -> {:?}", l, piop3z::verify(p, &vt, &vperm, &ctx).map(|_| "ACCEPT"));
            let nz = pr.z.len();
            for (pos, l) in [(0, "changed first byte of the argument"), (nz / 3, "changed byte at 1/3 of the argument"), (nz / 2, "changed byte at 1/2 of the argument"), (nz - 1, "changed last byte of the argument")] {
                let mut p2 = pr.clone(); p2.z[pos] ^= 1; chk(&p2, l);
            }
            let mut p2 = pr.clone(); p2.z.pop(); chk(&p2, "truncated argument");
            { let step = nz / 199; let mut rej = 0; let mut tot = 0;
              for pos in (0..nz).step_by(step) { let mut p2 = pr.clone(); p2.z[pos] ^= 0x10; tot += 1; rej += piop3z::verify(&p2, &vt, &vperm, &ctx).is_err() as usize; }
              println!("  {:34} -> {}/{} rejected", "sweep of altered argument bytes", rej, tot); }
            let mut p2 = pr.clone(); p2.z.push(0); chk(&p2, "extended argument");
            let mut p2 = pr.clone(); p2.c1.rt[0] ^= 1; chk(&p2, "changed first root");
            let mut p2 = pr.clone(); p2.c2.rt[0] ^= 1; chk(&p2, "changed second root");
            let mut p2 = pr.clone(); p2.c2.salt[0] ^= 1; chk(&p2, "changed Fiat-Shamir salt of a root");
            let mut p2 = pr.clone(); p2.ew[0][0] = p2.ew[0][0].add(&one()); chk(&p2, "changed claimed evaluation (witness)");
            let mut p2 = pr.clone(); p2.eh[0][0] = p2.eh[0][0].add(&one()); chk(&p2, "changed claimed evaluation (helper)");
            let mut p2 = pr.clone(); p2.gr = p2.gr.add(&one()); chk(&p2, "changed evaluation of g");
            let mut p2 = pr.clone(); p2.fs[0] ^= 1; chk(&p2, "changed salt of a short message");
            let mut p2 = pr.clone(); p2.fs.push(0); chk(&p2, "extra salt byte");
            let c2 = context(&format!("{nonce} (another)"));
            println!("  {:34} -> {:?}", "another nonce (replay)", piop3z::verify(&pr, &vt, &vperm, &c2).map(|_| "ACCEPT"));
        }
        pz = Some(pr);
    } else {
        let mut rng = Rng::from_os();
        let t0 = Instant::now(); let pr = piop3::prove(&tabs, &perm, &pcs, &mut rng, std::env::var("ISOZK_LOOKUP_TAMPER").is_ok(), std::env::var("ISOZK_TIMING").is_ok(), &ctx); let tp = t0.elapsed().as_secs_f64();
        let t0 = Instant::now(); let res = piop3::verify(&pr, &vt, &vperm, &pcs, &ctx); let tv = t0.elapsed().as_secs_f64();
        println!("proof against the verifier's own tables {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
        // the cost of the configuration of the simulation-extractability theorem, within the size above, and the
        // quantities k, q, l of the Merkle hiding bound: leaf salts of lambda + 40 bits need 2kql <= 2^40
        { let (nl, ns) = (pr.op.opened_leaves(), pr.fs.len() / field::SHORT_SALTS);
          let (k, q, l) = (ns + 2 + pr.op.ops.len() - 1, pcs.t, pcs::MAX_LEAVES.load(std::sync::atomic::Ordering::Relaxed));
          println!("  of which: {} committed short messages, {} B of salts ({} B each); {} opened leaves, {} B of leaf salts, {} B more than with lambda-bit salts",
              ns, pr.fs.len(), field::SHORT_SALTS, nl, nl * pcs::SALT_LEAF, nl * (pcs::SALT_LEAF - pcs::SALT));
          println!("  hiding bound: k = {} prover moves, q = {} leaves read per word, l = 2^{} leaves per word, log2(2kql) = {:.1} (limit 40)",
              k, q, l.trailing_zeros(), ((2 * k * q * l) as f64).log2()); }
        if a0.iter().any(|s| s == "--forge") { forge_tests(&tabs, &perm, &pcs, &ctx, &mut rng); }
        if tests {
            // the batched opening: both committed words share one folding chain
            let chk = |p: &piop3::Proof, l: &str| println!("  {:34} -> {:?}", l, piop3::verify(p, &vt, &vperm, &pcs, &ctx).map(|_| "ACCEPT"));
            let mut p2 = pr.clone(); p2.op.sel[2] = p2.op.sel[2].add(&one()); chk(&p2, "changed selector round");
            let mut p2 = pr.clone(); { let o = &mut p2.op.second.vals; let k = *o.keys().next().unwrap(); o.get_mut(&k).unwrap()[0] = o[&k][0].add(&one()); } chk(&p2, "changed second word's leaf value");
            let mut p2 = pr.clone(); { let o = &mut p2.op.ops[0].vals; let k = *o.keys().next().unwrap(); o.get_mut(&k).unwrap()[1] = o[&k][1].add(&one()); } chk(&p2, "changed first word's leaf value");
            let mut p2 = pr.clone(); p2.op.ood0[1] = p2.op.ood0[1].add(&one()); chk(&p2, "changed second out-of-domain answer");
            let mut p2 = pr.clone(); p2.op.fin[0] = p2.op.fin[0].add(&one()); chk(&p2, "changed final message");
            // the committed short messages: their salts are bound by the transcript, and all must be used
            let mut p2 = pr.clone(); p2.fs[0] ^= 1; chk(&p2, "changed salt of a short message");
            let mut p2 = pr.clone(); let n = p2.fs.len(); p2.fs[n - 1] ^= 1; chk(&p2, "changed last Fiat-Shamir salt");
            let mut p2 = pr.clone(); p2.fs.pop(); chk(&p2, "missing salt byte");
            let mut p2 = pr.clone(); p2.fs.push(0); chk(&p2, "extra salt byte");
            { let o = &pr.op.ops[0].salts; let k = *o.keys().next().unwrap(); let mut p2 = pr.clone(); p2.op.ops[0].salts.get_mut(&k).unwrap()[0] ^= 1; chk(&p2, "changed leaf salt"); }
            let c2 = context(&format!("{nonce} (another)"));
            println!("  {:34} -> {:?}", "another nonce (replay)", piop3::verify(&pr, &vt, &vperm, &pcs, &c2).map(|_| "ACCEPT"));
            let mut pcs2 = pcs::Pcs::new(pcs.l, pcs.b, pcs.a, pcs.f0, pcs.t + 1);
            pcs2.diag = pcs.diag;
            println!("  {:34} -> {:?}", "other PCS parameters", piop3::verify(&pr, &vt, &vperm, &pcs2, &ctx).map(|_| "ACCEPT"));
        }
        pb = Some(pr);
    }
    let vf = |vt2: &[piop3::Tab], vp: &[u64], cx: &[u8]| -> Result<(), String> {
        match (&pz, &pb) { (Some(z), _) => piop3z::verify(z, vt2, vp, cx), (None, Some(b)) => piop3::verify(b, vt2, vp, &pcs, cx), _ => unreachable!() }
    };
    if tests && opts0.tied && std::env::var("ISOZK_CRED").is_err() {
        circuit::set_opts(circuit::Opts { msg: format!("{} (altered)", opts0.msg), tied: true, tamper: 0 });
        let (vt2, vperm2, _) = circuit::build(&pv, &p2, false, None);
        println!("  {:34} -> {:?}", "another message", vf(&vt2, &vperm2, &ctx).map(|_| "ACCEPT"));
        circuit::set_opts(circuit::Opts { msg: opts0.msg.clone(), tied: false, tamper: 0 });
        let (vt2, vperm2, _) = circuit::build(&pv, &p2, false, None);
        println!("  {:34} -> {:?}", "statement without the tie", vf(&vt2, &vperm2, &ctx).map(|_| "ACCEPT"));
        circuit::set_opts(opts0.clone());
    }
    if tests && std::env::var("ISOZK_CRED").is_ok() {
        let kk: usize = std::env::var("ISOZK_CRED").unwrap().parse().unwrap(); let pm = circuit::pred_mode();
        let mut cases = vec![(2u8, "pseudonym changed"), (3, "scope changed")];
        if kk >= 4 || (pm == "bool" && kk >= 2) { cases.insert(0, (1, "disclosed value changed")); }
        if pm == "range" && kk >= 2 { cases.push((4, "predicate a_2 <= 1980 (false)")); }
        if std::env::var("ISOZK_NT").is_ok() { cases.push((5, "registry root changed")); }
        if std::env::var("ISOZK_REV").is_ok() { cases.push((6, "revocation ciphertext changed")); cases.push((7, "ciphertext said to encrypt a_3")); }
        if std::env::var("ISOZK_CRL").is_ok() { cases.push((8, "root of valid handles changed")); }
        if std::env::var("ISOZK_DENY").is_ok() { cases.push((9, "root of revoked handles changed")); }
        if std::env::var("ISOZK_BLIND").is_ok() { cases.push((10, "disclosed serial number changed")); }
        if std::env::var("ISOZK_OFFLINE_C").is_ok() { cases.push((11, "off-line response changed")); }
        if std::env::var("ISOZK_WRT").is_ok() { cases.push((12, "commitment of the showing changed")); }
        for (tm, l) in cases {
            circuit::set_opts(circuit::Opts { tamper: tm, ..opts0.clone() });
            let (vt2, vperm2, _) = circuit::build(&pv, &p2, false, None);
            println!("  {:34} -> {:?}", l, vf(&vt2, &vperm2, &ctx).map(|_| "ACCEPT"));
        }
        circuit::set_opts(circuit::Opts { tied: false, ..opts0.clone() });
        let (vt2, vperm2, _) = circuit::build(&pv, &p2, false, None);
        println!("  {:34} -> {:?}", "statement without the tie", vf(&vt2, &vperm2, &ctx).map(|_| "ACCEPT"));
        circuit::set_opts(opts0.clone());
    }
    for (l, k2) in &alt {
        let pv2 = circuit::public_view(&tr, k2, tr.gl_lvl.len() - 1);
        let (vt2, vperm2, _) = circuit::build(&pv2, &p2, false, None);
        println!("  {:34} -> {:?}", l, vf(&vt2, &vperm2, &ctx).map(|_| "ACCEPT"));
    }
}

/// Fiat-Shamir context: protocol version, level and the verifier's nonce.
fn context(nonce: &str) -> Vec<u8> {
    let mut c = format!("IsoZKPPS level {} nonce ", field::lvl::NAME).into_bytes(); c.extend_from_slice(nonce.as_bytes()); c
}


/// What constrains cell (col, row) of table `ti`: a gate of its row, a copy constraint, or the range lookup.
fn cell_status(tabs: &[piop3::Tab], perm: &[u64], ti: usize, col: usize, row: usize) -> String {
    let x = &tabs[ti]; let mut s = vec![];
    let mut w: Vec<F> = x.cols.iter().map(|c| c[row].clone()).collect(); w[col] = w[col].add(&one());
    let p: Vec<F> = x.pubcols.iter().map(|c| c[row].clone()).collect();
    let mut e = vec![]; piop3::gates(&x.name, &w, &p, &mut e);
    if e.iter().any(|y| !eq(y, &zero())) { s.push("gate"); }
    for (k, cols) in x.wired.iter().enumerate() { for (j, &cc) in cols.iter().enumerate() { if cc == col {
        let id = x.cid(k, row, if x.pt[k] { j } else { 0 }) as usize; if id < perm.len() && perm[id] != id as u64 { s.push("wire"); } } } }
    if let Some(piop3::Lk::Query { col: lc, sel }) = x.lk { if lc == col && !eq(&x.pubcols[sel][row], &zero()) { s.push("lookup"); } }
    if s.is_empty() { "unconstrained".into() } else { s.join("+") }
}
fn rnd(rng: &mut Rng, n: usize) -> usize { let b = rng.salt(); let mut v = 0usize; for &x in b.iter().take(8) { v = (v << 8) | x as usize; } v % n }
/// A prover that patches every round polynomial so that the sumcheck passes, on tables with one cell changed
/// (the tables of the whole statement, in the order op, step, doubling, PLONK).
fn forge_tests(tabs: &[piop3::Tab], perm: &[u64], pcs: &pcs::Pcs, ctx: &[u8], rng: &mut Rng) {
    let tabs = tabs.to_vec(); let (perm, pcs, ctx) = (perm.to_vec(), pcs, ctx.to_vec());
    let run = |tt: &Vec<piop3::Tab>, label: &str, rng: &mut Rng| {
        let pr = piop3::prove(tt, &perm, pcs, rng, true, false, &ctx);
        println!("  {:50} -> {:?}", label, piop3::verify(&pr, tt, &perm, pcs, &ctx));
    };
    let one_cell = |ti: usize, col: usize, row: usize, label: &str, rng: &mut Rng| {
        let st = cell_status(&tabs, &perm, ti, col, row);
        let mut t2 = tabs.clone(); t2[ti].cols[col][row] = t2[ti].cols[col][row].add(&one());
        run(&t2, &format!("{label} [{}:{col}:{row}, {st}]", tabs[ti].name), rng);
    };
    let pm = circuit::path_mode();
    if !pm { one_cell(3, 2, 100, "one gluing wire changed", rng); }
    let only_nt = std::env::var("ISOZK_FORGE_NT_ONLY").is_ok();
    // the path version has no chain tables: only the cells sampled at random, in every table with rows
    if !only_nt && pm {
        for ti in 0..tabs.len() { if tabs[ti].m == 0 { continue; } let mut n = 0; let mut tries = 0;
            while n < 3 && tries < 1000 { tries += 1;
                let col = rnd(rng, tabs[ti].cols.len()); let row = rnd(rng, tabs[ti].m);
                if cell_status(&tabs, &perm, ti, col, row) == "unconstrained" { continue; }
                one_cell(ti, col, row, "random constrained cell changed", rng); n += 1; } }
    }
    if !only_nt && !pm {
    // the first constrained cell at or after a row, in the PLONK table's wires
    let near = |row: usize| -> (usize, usize) { for r in row..tabs[3].m { for col in 0..3 { if cell_status(&tabs, &perm, 3, col, r) != "unconstrained" { return (col, r); } } } panic!("no constrained cell") };
    let (cc6, rr6) = near(6000); one_cell(3, cc6, rr6, "one challenge-chain wire changed", rng);
    one_cell(3, 2, 10750, "one splitting wire changed", rng);
    let (cch, rrh) = near(tabs[3].m - 2759); one_cell(3, cch, rrh, "one hash wire changed", rng);
    one_cell(2, 5, 50, "one ladder output changed", rng);
    one_cell(0, 0, 0, "first chain input changed", rng);
    one_cell(0, 20, 0, "epoch-0 U changed", rng);
    let g = tabs[3].m - 1; one_cell(3, 0, g, "last tie gate input changed", rng);
    one_cell(3, 2, g, "unused wire of last gate (free)", rng);
    // cells sampled at random among the constrained ones, two per table
    for ti in 0..tabs.len() { let mut n = 0; let mut tries = 0;
        while n < 2 && tries < 1000 { tries += 1;
            let col = rnd(rng, tabs[ti].cols.len()); let row = rnd(rng, tabs[ti].m);
            if cell_status(&tabs, &perm, ti, col, row) == "unconstrained" { continue; }
            one_cell(ti, col, row, "random constrained cell changed", rng); n += 1; } }
    }
    // non-transferability: cells sampled in the binding's gates
    if let Some((g0, g1)) = circuit::nt_range() { let pl = tabs.iter().position(|x| x.name == "pl").unwrap(); let mut n = 0; let mut tries = 0;
        let want: usize = std::env::var("ISOZK_FORGE_NT_N").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
        while n < want && tries < 1000 { tries += 1;
            let col = rnd(rng, 3); let row = g0 + rnd(rng, g1 - g0);
            if cell_status(&tabs, &perm, pl, col, row) == "unconstrained" { continue; }
            one_cell(pl, col, row, "binding gate cell changed", rng); n += 1; } }
}

/// isozk --gadget-tests: the nonsingularity check A^2 != 4 of the gluing, on its own.
fn run_gadget_tests() {
    std::env::set_var("ISOZK_NOCHK", "1");
    for (label, av) in [("A = 2 (singular)", c(2)), ("A = -2 (singular)", c(2).neg()), ("A = 3 (nonsingular)", c(3))] {
        let mut cc = circuit::Circ::new(true); let aw = cc.inp(av); circuit::nonsingular(&mut cc, aw);
        println!("  {:24} all gates hold: {}", label, cc.check());
    }
}

/// isozk --chain4 <mike trace> [e] [b a f t] [--tests]: the dimension-4 chain of revocation, alone.
fn run_chain4(a: &[String]) {
    let ctx = context("chain4");
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let e = num(3, 228); let (b, ar, f, t) = (num(4, 3), num(5, 2), num(6, 6), num(7, 43));
    let sc = table4::schedule(e);
    let t0 = Instant::now(); let w = table4::witness(&a[2], 0, &sc);
    let (tabs, perm) = table4::standalone(&sc, Some(&w));
    println!("witness from the trace, schedule from e = {e}: {:.1} s; failing rows: {}", t0.elapsed().as_secs_f64(), table4::check(&tabs));
    let (vt, vp) = table4::standalone(&sc, None);
    println!("verifier's public data equal: {}", perm == vp && tabs.iter().zip(&vt).all(|(x, y)| x.pubcols.iter().zip(&y.pubcols).all(|(u, v)| u.iter().zip(v).all(|(p, q)| eq(p, q)))));
    for x in &tabs { println!("table {}: {} rows -> {}, {} columns, {} wired", x.name, x.m, x.n, x.cols.len(), x.ncell()); }
    let pcs = pcs::Pcs::new(tabs.iter().map(|x| x.n).max().unwrap().trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop3::prove(&tabs, &perm, &pcs, &mut rng, false, true, &ctx); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop3::verify(&pr, &vt_with(&vt, &tabs), &perm, &pcs, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    if !a.iter().any(|s| s == "--tests") { return; }
    let run = |tb: &Vec<piop3::Tab>, label: &str, rng: &mut Rng| {
        let pr = piop3::prove(tb, &perm, &pcs, rng, true, false, &ctx);
        println!("  {:40} -> {:?}", label, piop3::verify(&pr, &vt_with(&vt, &tabs), &perm, &pcs, &ctx));
    };
    let mut t2 = tabs.clone(); t2[0].cols[table4::O_R2 + 3][100] = t2[0].cols[table4::O_R2 + 3][100].add(&one()); run(&t2, "one output cell changed", &mut rng);
    let mut t2 = tabs.clone(); t2[1].cols[table4::S_D + 7][10] = t2[1].cols[table4::S_D + 7][10].add(&one()); run(&t2, "codomain constant changed", &mut rng);
    let dr = (1..tabs[1].m).find(|&i| !eq(&tabs[1].pubcols[2][i], &zero())).unwrap();
    let mut t2 = tabs.clone(); t2[1].cols[table4::S_K + 3][dr] = zero(); run(&t2, "domain factor not invertible", &mut rng);
    // a doubling recomputed consistently from a changed input: gates hold, the copy constraint fails
    let mut t2 = tabs.clone(); let i = 30;
    let rin: table4::P16 = std::array::from_fn(|j| if j == 0 { t2[0].cols[j][i].add(&one()) } else { t2[0].cols[j][i].clone() });
    let s: table4::P16 = std::array::from_fn(|j| rin[j].sqr()); let hs = table4::had16(&s);
    let sig = !eq(&t2[0].pubcols[0][i], &zero());
    for j in 0..16 {
        let u = t2[0].cols[table4::O_U + j][i].clone(); let v = t2[0].cols[table4::O_V + j][i].clone();
        t2[0].cols[j][i] = rin[j].clone();
        if sig { let q = hs[j].sqr(); t2[0].cols[table4::O_Q + j][i] = q.clone(); t2[0].cols[table4::O_RR + j][i] = q.mul(&v); } else { t2[0].cols[table4::O_RR + j][i] = hs[j].mul(&u); }
    }
    let r: Vec<F> = (0..16).map(|j| t2[0].cols[table4::O_RR + j][i].clone()).collect(); let hr = table4::had16(&r);
    for j in 0..16 { let u = t2[0].cols[table4::O_U + j][i].clone(); t2[0].cols[table4::O_R2 + j][i] = if sig { hr[j].mul(&u) } else { hr[j].clone() }; }
    println!("  (tampered row satisfies its gates: {})", table4::check(&t2) == 0);
    run(&t2, "gates hold, input not copied", &mut rng);
}
fn vt_with(vt: &[piop3::Tab], _p: &[piop3::Tab]) -> Vec<piop3::Tab> { vt.to_vec() }

/// isozk --glue4 <mike trace> [e] [b a f t] [--tests]: the gluing (PLONK) and the dimension-4 chain of revocation.
fn run_glue4(a: &[String]) {
    let ctx = context("glue4");
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let e = num(3, 228); let (b, ar, f, t) = (num(4, 3), num(5, 2), num(6, 6), num(7, 43));
    let sc = table4::schedule(e); let w = table4::witness(&a[2], 0, &sc);
    let gi = gl4::read(&a[2], 0);
    let mut cc = circuit::Circ::new(true); let go = gl4::gluing(&mut cc, &gi);
    let nul_ok = go.null.iter().zip(&gi.gnull).all(|(x, y)| eq(&cc.v(*x), y));
    let out_ok = go.out.len() == gi.gout.len() && go.out.iter().zip(&gi.gout).all(|(o, g)| o.iter().zip(g).all(|(x, y)| eq(&cc.v(*x), y)));
    println!("gluing: {} gates, all hold: {}, null point = trace: {}, {} outputs = trace: {}", go.gates, cc.check(), nul_ok, go.out.len(), out_ok);
    let (tabs, perm) = table4::with_plonk(&sc, Some(&w), &cc, &go.null, &go.out);
    let mut vc = circuit::Circ::new(false); let gv = gl4::gluing(&mut vc, &gi);
    let (vt, vp) = table4::with_plonk(&sc, None, &vc, &gv.null, &gv.out);
    let same = vp == perm && tabs.iter().zip(&vt).all(|(x, y)| x.n == y.n && x.pubcols.iter().zip(&y.pubcols).all(|(u, v)| u.iter().zip(v).all(|(p, q)| eq(p, q))));
    println!("verifier's public data equal: {same}; failing rows: {}", table4::check(&tabs[..2]));
    for x in &tabs { println!("table {}: {} rows -> {}, {} columns, {} wired", x.name, x.m, x.n, x.cols.len(), x.ncell()); }
    let pcs = pcs::Pcs::new(tabs.iter().map(|x| x.n).max().unwrap().trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop3::prove(&tabs, &perm, &pcs, &mut rng, false, true, &ctx); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop3::verify(&pr, &vt, &perm, &pcs, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    if !a.iter().any(|s| s == "--tests") { return; }
    // the gluing's null point not the chain's: change one value in the PLONK table that feeds it
    let mut t2 = tabs.clone(); let i = tabs[2].m - 1; t2[2].cols[2][i] = t2[2].cols[2][i].add(&one());
    let pr = piop3::prove(&t2, &perm, &pcs, &mut rng, true, false, &ctx); println!("  {:40} -> {:?}", "last gluing gate output changed", piop3::verify(&pr, &vt, &perm, &pcs, &ctx));
    let mut t2 = tabs.clone(); t2[1].cols[table4::S_N][0] = t2[1].cols[table4::S_N][0].add(&one());
    let pr = piop3::prove(&t2, &perm, &pcs, &mut rng, true, false, &ctx); println!("  {:40} -> {:?}", "chain's first null point changed", piop3::verify(&pr, &vt, &perm, &pcs, &ctx));
}

/// The single PLONK table of a statement of hashes and ranges, and its wiring.
fn stmt_tabs(mut cc: circuit::Circ) -> (Vec<piop3::Tab>, Vec<u64>, usize, bool) {
    if cc.gates.len().is_power_of_two() { let z = cc.konst(zero()); let _ = z; }
    let ok = !cc.wit || cc.check();
    let np = cc.gates.len().next_power_of_two();
    let mut pcols = vec![vec![zero(); np]; 3];
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(x) = g.w[k] { pcols[k][i] = cc.vals[x].clone(); } } }
    let mut psel: Vec<Vec<F>> = (0..5).map(|k| { let mut v: Vec<F> = cc.gates.iter().map(|g| g.q[k].clone()).collect(); v.resize(np, zero()); v }).collect();
    psel.push(vec![zero(); np]); psel.push((0..np).map(|i| c((i < cc.gates.len()) as u64)).collect());
    let tabs = vec![piop3::Tab { name: "pl".into(), n: np, m: cc.gates.len(), cols: pcols, pubcols: psel, wired: vec![vec![0], vec![1], vec![2]], pt: vec![false; 3], base: 0, lk: None }];
    let total = tabs[0].ncell() * np;
    let mut cls: std::collections::BTreeMap<usize, Vec<usize>> = std::collections::BTreeMap::new();
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(x) = g.w[k] { cls.entry(x).or_default().push(tabs[0].cid(k, i, 0) as usize); } } }
    let mut perm: Vec<u64> = (0..total as u64).collect();
    for cl in cls.values() { for t in 0..cl.len() { perm[cl[t]] = cl[(t + 1) % cl.len()] as u64; } }
    (tabs, perm, cc.gates.len(), ok)
}
/// isozk --stmt aon|iss <poseidon2 json> [--tests]: a statement of hashes and ranges without a signature, as one PLONK
/// table, on the zo0k opening (set ISOZK_OPEN=zw).
fn run_stmt(a: &[String]) {
    std::env::set_var("ISOZK_HASHTAB", "gates"); std::env::set_var("ISOZK_LOOKUP", "0");
    let kind = a[2].as_str(); let p2 = circuit::load_poseidon2(&a[3]); let ctx = context(&format!("statement {kind}"));
    let build = |wit: bool, tamper: u8| -> (Vec<piop3::Tab>, Vec<u64>, usize, bool) {
        let mut cc = circuit::Circ::new(wit); circuit::small_statement(&mut cc, &p2, kind, tamper); stmt_tabs(cc)
    };
    let (tabs, perm, ng, ok) = build(true, 0); let (vt, vp, _, _) = build(false, 0);
    println!("statement {kind}: {ng} PLONK gates, all hold: {ok}, table of {} rows; verifier's wiring equal: {}", tabs[0].n, vp == perm);
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop3z::prove(&tabs, &perm, &mut rng, false, false, &ctx); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop3z::verify(&pr, &vt, &perm, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("[zo0k opening] proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    if !a.iter().any(|s| s == "--tests") { return; }
    let labels: &[&str] = if kind == "aon" { &["commitment a_1 changed", "ciphertext changed", "record key changed"] } else { &["commitment C changed", "policy threshold changed"] };
    for (k, l) in labels.iter().enumerate() { let (vt2, vp2, _, _) = build(false, k as u8 + 1);
        println!("  {:34} -> {:?}", l, piop3z::verify(&pr, &vt2, &vp2, &ctx)); }
    println!("  {:34} -> {:?}", "another context (replay)", piop3z::verify(&pr, &vt, &perm, &context("statement other")));
}

// ---------------------------------------------------------------- records (all-or-nothing non-transferability)
/// The symmetric cipher of the records: a SHAKE256 stream under the key, then a 32-byte SHAKE256 tag of the ciphertext.
fn rec_xof(label: &[u8], kappa: &F, data: &[u8], n: usize) -> Vec<u8> {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut h = sha3::Shake256::default(); h.update(b"NACRE-record-"); h.update(label);
    h.update(&kappa.re.encode()); h.update(&kappa.im.encode()); h.update(data);
    let mut o = vec![0u8; n]; h.finalize_xof().read(&mut o); o
}
fn rec_seal(kappa: &F, pt: &[u8]) -> Vec<u8> {
    let ks = rec_xof(b"enc", kappa, &[], pt.len());
    let mut e: Vec<u8> = pt.iter().zip(&ks).map(|(x, y)| x ^ y).collect();
    let tag = rec_xof(b"mac", kappa, &e, 32); e.extend_from_slice(&tag); e
}
fn rec_unseal(kappa: &F, e: &[u8]) -> Option<Vec<u8>> {
    if e.len() < 32 { return None; }
    let (body, tag) = e.split_at(e.len() - 32);
    if rec_xof(b"mac", kappa, body, 32) != tag { return None; }
    let ks = rec_xof(b"enc", kappa, &[], body.len()); Some(body.iter().zip(&ks).map(|(x, y)| x ^ y).collect())
}
/// A published record (a1, ct, E), as the issuer writes it and anyone reads it.
#[derive(Clone)]
struct Record { a1: F, ct: Vec<F>, e: Vec<u8> }
fn f_hex(x: &F) -> String { assert!(eq(&F { re: x.re.clone(), im: zero().re }, x), "record value outside F_p"); hex::encode(x.re.encode()) }
fn f_unhex(h: &str) -> F { let mut b = hex::decode(h).unwrap(); if b.len() < 64 { b.resize(64, 0); } F { re: Fp::decode_reduce(&b), im: zero().re } }
impl Record {
    fn write(&self, path: &str) {
        let ct: Vec<String> = self.ct.iter().map(f_hex).collect();
        std::fs::write(path, format!("a1 = {}\nct = {}\nE = {}\n", f_hex(&self.a1), ct.join(" "), hex::encode(&self.e))).unwrap();
    }
    fn read(path: &str) -> Record {
        let s = std::fs::read_to_string(path).unwrap();
        let get = |k: &str| s.lines().find_map(|l| l.split_once('=').filter(|(a, _)| a.trim() == k).map(|(_, v)| v.trim().to_string())).unwrap();
        Record { a1: f_unhex(&get("a1")), ct: get("ct").split_whitespace().map(f_unhex).collect(), e: hex::decode(get("E")).unwrap() }
    }
}
/// The issuer's side: with the proof accepted for (a1, ct, kappa) and a1 the first attribute of mu, the record of
/// the credential (mu, sigma); None if the attribute vector is not on this commitment.
fn issue_record(rec: &circuit::Rec, mu: &[u8], sigma: &[u8]) -> Option<Record> {
    let nb = field::lvl::NB; let tag = b"IsoZKPPS-attrs";
    if mu.len() < tag.len() + nb || mu[tag.len()..tag.len() + nb] != rec.a1.re.encode()[..] { return None; }
    let mut pt = (mu.len() as u32).to_le_bytes().to_vec(); pt.extend_from_slice(mu); pt.extend_from_slice(sigma);
    Some(Record { a1: rec.a1.clone(), ct: rec.ct.clone(), e: rec_seal(&rec.kappa, &pt) })
}
/// Recover(s, record): the credential (mu, sigma, hidden attributes, r), or None.
fn recover(p2: &circuit::P2, s: &F, rec: &Record) -> Option<(Vec<u8>, Vec<u8>, Vec<F>, F)> {
    let (hidden, r, kappa) = circuit::rec_open(p2, s, &rec.a1, &rec.ct)?;
    let pt = rec_unseal(&kappa, &rec.e)?;
    if pt.len() < 4 { return None; }
    let ml = u32::from_le_bytes(pt[..4].try_into().unwrap()) as usize; if pt.len() < 4 + ml { return None; }
    Some((pt[4..4 + ml].to_vec(), pt[4 + ml..].to_vec(), hidden, r))
}
/// isozk --record <poseidon2 json> <credential .rsp> <out prefix> [--tests]: all-or-nothing non-transferability,
/// both sides. The user (the mock credential's secret; ISOZK_BLIND=j for blind issuance) computes the record values
/// and proves them; the issuer verifies the proof from the public values, checks that the attribute vector is on
/// the commitment, and publishes the record <out>.rec with the credential of the file encrypted; Recover reads the
/// record back and returns the credential, written to <out>.rsp in the format of the input.
fn run_record(a: &[String]) {
    std::env::set_var("ISOZK_HASHTAB", "gates"); std::env::set_var("ISOZK_LOOKUP", "0");
    let p2 = circuit::load_poseidon2(&a[2]); let out = &a[4]; let ctx = context("record");
    let text = std::fs::read_to_string(&a[3]).unwrap();
    let get = |k: &str| text.lines().find_map(|l| l.split_once('=').filter(|(x, _)| x.trim() == k).map(|(_, v)| v.trim().to_string())).unwrap();
    let mu = hex::decode(get("msg")).unwrap(); let sm = hex::decode(get("sm")).unwrap(); let sigma = sm[..sm.len() - mu.len()].to_vec();
    let k = (mu.len() - 14) / field::lvl::NB;
    // the user
    let (_, _, sv, rv) = circuit::mock_cred(&p2, k); let hidden = circuit::blind_hidden().unwrap_or_default();
    assert!(circuit::cred_message(&p2, k) == mu, "the file's message is not the mock credential's attribute vector (same ISOZK_BLIND?)");
    let rec = circuit::rec_make(&p2, &sv, &hidden, &rv);
    let build = |pv: &circuit::Rec, w: Option<(&F, &[F], &F)>| { let mut cc = circuit::Circ::new(w.is_some()); circuit::rec_statement(&mut cc, &p2, pv, w); stmt_tabs(cc) };
    let (tabs, perm, ng, ok) = build(&rec, Some((&sv, &hidden[..], &rv)));
    let mut rng = Rng::from_os();
    let t0 = Instant::now(); let pr = piop3z::prove(&tabs, &perm, &mut rng, false, false, &ctx); let tp = t0.elapsed().as_secs_f64();
    println!("user: record values for a credential of {k} attributes and {} hidden; record proof: {ng} PLONK gates, all hold: {ok}, table of {} rows", hidden.len(), tabs[0].n);
    // the issuer: public values only
    let (vt, vp, _, _) = build(&rec, None);
    let t0 = Instant::now(); let res = piop3z::verify(&pr, &vt, &vp, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("[zo0k opening] proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.clone().map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    if res.is_err() { println!("issuer: proof rejected, nothing issued"); return; }
    let record = issue_record(&rec, &mu, &sigma).expect("attribute vector not on the commitment");
    let path = format!("{out}.rec"); record.write(&path);
    println!("issuer: record published in {path}: {} bytes ({} field elements, {} bytes of ciphertext)", std::fs::metadata(&path).unwrap().len(), 1 + record.ct.len(), record.e.len());
    // Recover, from the published file
    let published = Record::read(&path);
    let got = recover(&p2, &sv, &published);
    let same = matches!(&got, Some((m, s, h, r)) if *m == mu && *s == sigma && h.len() == hidden.len() && h.iter().zip(&hidden).all(|(x, y)| eq(x, y)) && eq(r, &rv));
    println!("Recover(s, record) returns the credential (mu, sigma, hidden attributes, r): {same}");
    if let Some((m, s, _, _)) = &got {
        let mut smb = s.clone(); smb.extend_from_slice(m);
        std::fs::write(format!("{out}.rsp"), format!("count = {}\nmlen = {}\nmsg = {}\npk = {}\nsmlen = {}\nsm = {}\n", get("count"), m.len(), hex::encode(m), get("pk"), smb.len(), hex::encode(&smb))).unwrap();
        println!("recovered credential written to {out}.rsp");
    }
    if !a.iter().any(|s| s == "--tests") { return; }
    let show = |l: &str, r: bool| println!("  {:44} -> {}", l, if r { "REFUSED" } else { "NOT REFUSED" });
    show("Recover with another secret", recover(&p2, &sv.add(&one()), &published).is_none());
    let mut r2 = published.clone(); r2.ct[0] = r2.ct[0].add(&one()); show("Recover, record's ct changed", recover(&p2, &sv, &r2).is_none());
    let mut r2 = published.clone(); r2.a1 = r2.a1.add(&one()); show("Recover, record's commitment changed", recover(&p2, &sv, &r2).is_none());
    let mut r2 = published.clone(); r2.e[7] ^= 1; show("Recover, record's ciphertext E changed", recover(&p2, &sv, &r2).is_none());
    show("decryption of E under another key", rec_unseal(&rec.kappa.add(&one()), &published.e).is_none());
    let mut mu2 = mu.clone(); mu2[14] ^= 1; show("issuer, attribute vector on another commitment", issue_record(&rec, &mu2, &sigma).is_none());
    let pubs: Vec<(&str, circuit::Rec)> = vec![
        ("commitment a_1 changed", circuit::Rec { a1: rec.a1.add(&one()), ..rec.clone() }),
        ("ct changed", { let mut x = rec.clone(); let l = x.ct.len() - 1; x.ct[l] = x.ct[l].add(&one()); x }),
        ("record key changed", circuit::Rec { kappa: rec.kappa.add(&one()), ..rec.clone() })];
    for (l, pv) in &pubs { let (vt2, vp2, _, _) = build(pv, None); show(&format!("issuer, proof against {l}"), piop3z::verify(&pr, &vt2, &vp2, &ctx).is_err()); }
    show("issuer, proof in another context (replay)", piop3z::verify(&pr, &vt, &vp, &context("record other")).is_err());
}

/// isozk --rev <mike trace> <poseidon2 json> [e] [b a f t] [--tests] [--no-prove]: the whole revocation statement.
fn run_rev(a: &[String]) {
    let ctx = context("revocation");
    let num = |i: usize, d: usize| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let e = num(4, 228); let (b, ar, f, t) = (num(5, 3), num(6, 2), num(7, 6), num(8, 43));
    let p2 = circuit::load_poseidon2(&a[3]);
    let ri = rev::read(&a[2], e);
    let attr = c(0x1d_c0ffee);
    let t0 = Instant::now();
    let mut cc = circuit::Circ::new(true); let mut db = rev::Db { rows: vec![], wires: vec![] };
    let ro = rev::build(&mut cc, &ri, &p2, &attr, None, &mut db, None);
    let sc = &ro.sc;
    println!("prover's build ({:.1} s): {} PLONK gates, all hold: {}; {} doubling rows, {} x-only rows, {} addition rows", t0.elapsed().as_secs_f64(), cc.gates.len(), cc.check(), db.rows.len(), ro.x1.rows.len(), ro.fb.rows.len());
    for (k, v) in &ro.gates { println!("  {:34} {:6} gates", k, v); }
    let (tabs, perm) = rev::tables(sc, ro.w4.as_ref(), &cc, &db, &ro);
    let bad: Vec<(String, usize)> = tabs.iter().map(|x| { let mut e = vec![]; let mut n = 0;
        for i in 0..x.m { let w: Vec<F> = x.cols.iter().map(|c| c[i].clone()).collect(); let p: Vec<F> = x.pubcols.iter().map(|c| c[i].clone()).collect();
            e.clear(); piop3::gates(&x.name, &w, &p, &mut e); if e.iter().any(|y| !eq(y, &zero())) { n += 1; } }
        (x.name.clone(), n) }).collect();
    println!("rows failing their gates, per table: {:?}", bad);
    // the verifier's build: public data only (E0, E_M and their bases, A_eph, ct)
    let mut vc = circuit::Circ::new(false); let mut vdb = rev::Db { rows: vec![], wires: vec![] };
    let vo = rev::build(&mut vc, &ri, &p2, &zero(), Some(&ro.ct), &mut vdb, None);
    let (vt, vp) = rev::tables(sc, None, &vc, &vdb, &vo);
    let same = vp == perm && tabs.iter().zip(&vt).all(|(x, y)| x.n == y.n && x.m == y.m && x.pubcols.iter().zip(&y.pubcols).all(|(u, v)| u.iter().zip(v).all(|(p, q)| eq(p, q))));
    println!("verifier's public data equal: {same}");
    for x in &tabs { println!("table {}: {} rows -> {}, {} columns, {} wired", x.name, x.m, x.n, x.cols.len(), x.ncell()); }
    if a.iter().any(|s| s == "--no-prove") { return; }
    let pcs = pcs::Pcs::new(tabs.iter().map(|x| x.n).max().unwrap().trailing_zeros() as usize, b, ar, f, t);
    let mut rng = Rng::from_os();
    if std::env::var("ISOZK_OPEN").map(|v| v == "zw").unwrap_or(false) {
        // revocation alone on the zo0k opening (timing and the honest proof only)
        let t0 = Instant::now(); let pr = piop3z::prove(&tabs, &perm, &mut rng, false, std::env::var("ISOZK_TIMING").is_ok(), &ctx); let tp = t0.elapsed().as_secs_f64();
        let t0 = Instant::now(); let res = piop3z::verify(&pr, &vt, &perm, &ctx); let tv = t0.elapsed().as_secs_f64();
        println!("[zo0k opening] proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
        return;
    }
    let t0 = Instant::now(); let pr = piop3::prove(&tabs, &perm, &pcs, &mut rng, false, true, &ctx); let tp = t0.elapsed().as_secs_f64();
    let t0 = Instant::now(); let res = piop3::verify(&pr, &vt, &perm, &pcs, &ctx); let tv = t0.elapsed().as_secs_f64();
    println!("proof {:?}: {:.0} kB, prove {:.2} s, verify {:.3} s", res.map(|_| "ACCEPT"), pr.size() as f64 / 1024.0, tp, tv);
    if !a.iter().any(|s| s == "--tests") { return; }
    // statement changes: another ciphertext, another ephemeral key
    for (label, ctv, aev) in [("ciphertext changed", ro.ct.add(&one()), ri.a_eph.clone()), ("ephemeral key changed", ro.ct.clone(), ri.a_eph.add(&one()))] {
        let mut ri2 = rev::read(&a[2], e); ri2.a_eph = aev;
        let mut vc = circuit::Circ::new(false); let mut vdb = rev::Db { rows: vec![], wires: vec![] };
        let vo = rev::build(&mut vc, &ri2, &p2, &zero(), Some(&ctv), &mut vdb, None);
        let (vt2, vp2) = rev::tables(sc, None, &vc, &vdb, &vo);
        println!("  {:40} -> {:?}", label, piop3::verify(&pr, &vt2, &vp2, &pcs, &ctx));
    }
    // witness changes; ISOZK_REV_WT=list of 1..3 selects them (default all)
    let sel: Vec<usize> = std::env::var("ISOZK_REV_WT").ok().map(|v| v.split(',').filter_map(|x| x.parse().ok()).collect()).unwrap_or(vec![1, 2, 3]);
    let cases: [(usize, usize, usize, bool, &str); 3] = [(2, 5, tabs[2].m / 2, false, "a 1-dimensional doubling changed"), (4, 2, 100, true, "a scalar bit flipped in one addition"), (3, 10, 300, false, "keygen chain value changed")];
    for (k, &(ti, col, i, flip, label)) in cases.iter().enumerate() { if !sel.contains(&(k + 1)) { continue; }
        let st = cell_status(&tabs, &perm, ti, col, i);
        let mut t2 = tabs.clone(); t2[ti].cols[col][i] = if flip { one().sub(&t2[ti].cols[col][i]) } else { t2[ti].cols[col][i].add(&one()) };
        let pr2 = piop3::prove(&t2, &perm, &pcs, &mut rng, true, false, &ctx);
        println!("  {:40} [{}:{col}:{i}, {st}] -> {:?}", label, tabs[ti].name, piop3::verify(&pr2, &vt, &perm, &pcs, &ctx)); }
}

/// isozk --fbench: cycles per F_p2 multiplication of the prover's field (rdtsc).
fn run_fbench() {
    let cyc = || unsafe { core::arch::x86_64::_rdtsc() };
    let mut rng = Rng::new(b"fbench"); let a = rng.f(); let mut b: Vec<F> = (0..8).map(|_| rng.f()).collect();
    let n = 1_000_000u64; let (mut best, mut best8) = (u64::MAX, u64::MAX);
    for _ in 0..7 { let s = cyc(); for _ in 0..n { b[0] = b[0].mul(&a); } best = best.min(cyc() - s); }
    for _ in 0..7 { let s = cyc(); for _ in 0..n / 8 { for k in 0..8 { b[k] = b[k].mul(&a); } } best8 = best8.min(cyc() - s); }
    let s = cyc(); let mut x = a.clone(); for _ in 0..n { x = x.sqr(); } let sq = cyc() - s;
    println!("sqisign-rs Fp2 mul: dependent {:.1} cycles, 8 independent chains {:.1} cycles/mul; sqr {:.1} ({})",
        best as f64 / n as f64, best8 as f64 / n as f64, sq as f64 / n as f64, eq(&b[0], &x) as u8 + eq(&b[7], &x) as u8);
}
