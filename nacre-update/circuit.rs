//! The circuit generator in Rust (port of plonk.py, gluing.py, ladder.py,
//! challenge.py, iso.py, splitting.py, hashgadget.py and tables.py): the same
//! gates in the same order, the same cell numbering and the same permutation.
//! With `wit = false` it builds the public part only (selectors, wiring) from
//! public data, as a verifier would.
use crate::field::*;
use crate::piop3::{Lk, Tab};
use crate::step;
use crate::table::{self, schedule, Kind, Prod, Pt};
use crate::{rev, table4};
use std::collections::{BTreeMap, HashMap};

// ---------------------------------------------------------------- field helpers
fn fz() -> F { zero() }
fn is0(x: &F) -> bool { eq(x, &zero()) }
fn fi() -> F { F::i_element() }
pub fn from_be_hex(h: &str) -> F {
    let h = h.trim_start_matches("0x"); let mut b = hex::decode(if h.len() % 2 == 1 { format!("0{h}") } else { h.to_string() }).unwrap();
    b.reverse(); if b.len() < 64 { b.resize(64, 0); }
    F { re: Fp::decode_reduce(&b), im: Fp::decode_reduce(&[0u8; 8]) }
}
use crate::field::lvl::{E12, E34, NBITS};
/// The square root of check_gadgets.sqrt (p = 3 mod 4), so that signs match.
pub fn sqrt_py(a: &F) -> F {
    let a1 = a.pow_vartime(&E34); let alpha = a1.mul(&a1).mul(a); let x0 = a1.mul(a);
    if eq(&alpha, &one().neg()) { fi().mul(&x0) } else { one().add(&alpha).pow_vartime(&E12).mul(&x0) }
}
fn rhs(a: &F, x: &F) -> F { x.sqr().mul(&x.add(a)).add(x) }
fn lift(a: &F, x: &F) -> (F, F) { (x.clone(), sqrt_py(&rhs(a, x))) }
pub fn aff_add(a: &F, p: &(F, F), q: &(F, F)) -> (F, F) {
    let l = q.1.sub(&p.1).mul(&q.0.sub(&p.0).inv());
    let x3 = l.sqr().sub(a).sub(&p.0).sub(&q.0);
    (x3.clone(), l.mul(&p.0.sub(&x3)).sub(&p.1))
}
pub fn aff_dbl(a: &F, p: &(F, F)) -> (F, F) {
    let (x, y) = p;
    let l = c(3).mul(&x.sqr()).add(&c(2).mul(&a.mul(x))).add(&one()).mul(&y.add(y).inv());
    let x3 = l.sqr().sub(a).sub(&x.add(x));
    (x3.clone(), l.mul(&x.sub(&x3)).sub(y))
}
fn jinv(a: &F) -> F { let a2 = a.sqr(); let t = a2.sub(&c(3)); c(256).mul(&t.sqr().mul(&t)).mul(&a2.sub(&c(4)).inv()) }
fn pow2(k: usize) -> F { let mut x = one(); for _ in 0..k { x = x.add(&x); } x }

/// Statement options shared by prover and verifier: the signed message, and
/// whether the challenge bits are tied to the hash (signatures of the modified scheme).
#[derive(Clone)]
pub struct Opts { pub msg: String, pub tied: bool, pub tamper: u8 }
static OPTS: std::sync::Mutex<Option<Opts>> = std::sync::Mutex::new(None);
pub fn set_opts(o: Opts) { *OPTS.lock().unwrap() = Some(o); }
pub fn opts() -> Opts { OPTS.lock().unwrap().clone().unwrap_or(Opts { msg: "KAT message".into(), tied: false, tamper: 0 }) }

// ---------------------------------------------------------------- the builder
pub type W = usize;
#[derive(Clone)]
pub struct Gate { pub q: [F; 5], pub w: [Option<W>; 3], pub lk: bool }
/// The hash table (see `gates_hp`): its rows, their public columns, and per permutation its first row, its number
/// of rows and the wires of its input and output.
#[derive(Default)]
pub struct HashTab { pub on: bool, pub rows: Vec<Vec<F>>, pub pubs: Vec<Vec<F>>, pub perms: Vec<(usize, usize, [W; 4], [W; 4])> }
pub struct Circ { pub vals: Vec<F>, pub gates: Vec<Gate>, pub wit: bool, one: Option<W>, pub ht: HashTab,
    /// the challenge's bits, when the statement ties them to the hash: the decomposition of the hash's output uses
    /// these wires as its low bits (they are boolean already), instead of new bits and one equality each
    pub tie: Option<Vec<W>> }
impl Circ {
    pub fn new(wit: bool) -> Self { Circ { vals: vec![], gates: vec![], wit, one: None, ht: HashTab::default(), tie: None } }
    pub fn v(&self, w: W) -> F { self.vals[w].clone() }
    pub fn new_w(&mut self, v: F) -> W { self.vals.push(if self.wit { v } else { fz() }); self.vals.len() - 1 }
    pub fn gate(&mut self, q: [F; 5], a: Option<W>, b: Option<W>, cc: Option<W>) { self.gates.push(Gate { q, w: [a, b, cc], lk: false }); }
    /// a lookup gate: its first wire is a byte, checked against the range table (no arithmetic constraint)
    pub fn byte(&mut self, a: W) { self.gates.push(Gate { q: std::array::from_fn(|_| fz()), w: [Some(a), None, None], lk: true }); }
    pub fn inp(&mut self, v: F) -> W { self.new_w(v) }
    pub fn konst(&mut self, k: F) -> W { let w = self.new_w(k.clone()); self.vals[w] = k.clone(); self.gate([one(), fz(), fz(), fz(), k.neg()], Some(w), None, None); w }
    pub fn mul(&mut self, a: W, b: W) -> W { let v = self.v(a).mul(&self.v(b)); let r = self.new_w(v); self.gate([fz(), fz(), one().neg(), one(), fz()], Some(a), Some(b), Some(r)); r }
    pub fn sqr(&mut self, a: W) -> W { self.mul(a, a) }
    pub fn lin(&mut self, ka: F, a: W, kb: F, b: Option<W>, k0: F) -> W {
        let mut v = ka.mul(&self.v(a)).add(&k0); if let Some(bb) = b { v = v.add(&kb.mul(&self.v(bb))); }
        let r = self.new_w(v); self.gate([ka, kb, one().neg(), fz(), k0], Some(a), b, Some(r)); r
    }
    pub fn add(&mut self, a: W, b: W) -> W { self.lin(one(), a, one(), Some(b), fz()) }
    pub fn sub(&mut self, a: W, b: W) -> W { self.lin(one(), a, one().neg(), Some(b), fz()) }
    pub fn scale(&mut self, k: F, a: W) -> W { self.lin(k, a, fz(), None, fz()) }
    pub fn neg(&mut self, a: W) -> W { self.lin(one().neg(), a, fz(), None, fz()) }
    pub fn lin1(&mut self, ka: F, a: W, k0: F) -> W { self.lin(ka, a, fz(), None, k0) }
    pub fn chk(&self, ok: bool, what: &str) { if self.wit && std::env::var("ISOZK_NOCHK").is_err() { assert!(ok, "{what}"); } }
    pub fn zero(&mut self, a: W) { self.gate([one(), fz(), fz(), fz(), fz()], Some(a), None, None); self.chk(is0(&self.v(a)), "assert_zero"); }
    pub fn nonzero(&mut self, a: W) -> W {
        let va = self.v(a); let iv = self.new_w(if is0(&va) { fz() } else { va.inv() });
        self.gate([fz(), fz(), fz(), one(), one().neg()], Some(a), Some(iv), None); self.chk(!is0(&va), "assert_nonzero"); iv
    }
    pub fn prod_zero(&mut self, a: W, b: W) { self.gate([fz(), fz(), fz(), one(), fz()], Some(a), Some(b), None); self.chk(is0(&self.v(a).mul(&self.v(b))), "prod_zero"); }
    pub fn boolean(&mut self, a: W) { self.gate([one(), fz(), fz(), one().neg(), fz()], Some(a), Some(a), None); }
    pub fn equal(&mut self, a: W, b: W) { self.gate([one(), one().neg(), fz(), fz(), fz()], Some(a), Some(b), None); self.chk(eq(&self.v(a), &self.v(b)), "equal"); }
    pub fn select(&mut self, bit: W, x1: W, x0: W) -> W { let d = self.sub(x1, x0); let m = self.mul(bit, d); self.add(x0, m) }
    pub fn sum(&mut self, ws: &[W]) -> W { let mut acc = ws[0]; for &w in &ws[1..] { acc = self.add(acc, w); } acc }
    pub fn had(&mut self, p: [W; 4]) -> [W; 4] {
        let t1 = self.add(p[0], p[1]); let t2 = self.sub(p[0], p[1]); let t3 = self.add(p[2], p[3]); let t4 = self.sub(p[2], p[3]);
        [self.add(t1, t3), self.add(t2, t4), self.sub(t1, t3), self.sub(t2, t4)]
    }
    pub fn sq4(&mut self, p: [W; 4]) -> [W; 4] { [self.sqr(p[0]), self.sqr(p[1]), self.sqr(p[2]), self.sqr(p[3])] }
    pub fn star(&mut self, p: [W; 4], q: [W; 4]) -> [W; 4] { [self.mul(p[0], q[0]), self.mul(p[1], q[1]), self.mul(p[2], q[2]), self.mul(p[3], q[3])] }
    pub fn check(&self) -> bool {
        self.gates.iter().all(|g| {
            let val = |k: usize| g.w[k].map(|w| self.vals[w].clone()).unwrap_or(fz());
            let (a, b, cc) = (val(0), val(1), val(2));
            is0(&g.q[0].mul(&a).add(&g.q[1].mul(&b)).add(&g.q[2].mul(&cc)).add(&g.q[3].mul(&a.mul(&b))).add(&g.q[4]))
        })
    }
}

// ---------------------------------------------------------------- the trace
#[derive(Default)]
pub struct Trace {
    pub chain: usize, pub ker_in: Vec<F>, pub ker_scalar: Vec<u64>, pub ker_out: Vec<F>, pub gl_curves: Vec<F>,
    pub gl_lvl: Vec<Vec<F>>, pub src: BTreeMap<usize, Vec<Pt>>, pub cods: Vec<Vec<Pt>>, pub com: Vec<F>,
    /// gluing images of the pushed points of the parity check (records PSRC)
    pub psrc: Vec<Pt>,
    /// the adapted null point of the product and the dual null point of the gluing's codomain (record GLNULL)
    pub glnull: Vec<Pt>,
}
pub fn read_trace(path: &str) -> Trace {
    let text = std::fs::read_to_string(path).expect("trace"); let mut t = Trace::default();
    let fl = |s: &str| -> Vec<F> { s.split(',').map(from_hex).collect() };
    for line in text.lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        match f[0] {
            "CHAIN" => t.chain = f[1].parse().unwrap(),
            "KER_IN" => t.ker_in = fl(f[2]),
            "KER_SCALAR" => t.ker_scalar = f[2].split(',').map(|w| u64::from_str_radix(w, 16).unwrap()).collect(),
            "KER_OUT" => t.ker_out = fl(f[2]),
            "GL_CURVES" => t.gl_curves = fl(f[2]),
            "GL_LVL" => t.gl_lvl.push(fl(f[2])),
            "SRC" => { t.src.insert(f[1].parse().unwrap(), f[2..].iter().map(|s| table::pt(s)).collect()); }
            "COD" => t.cods.push(f[2..].iter().map(|s| table::pt(s)).collect()),
            "COM" => t.com = fl(f[2]),
            "PSRC" => t.psrc.push(table::pt(f[2])),
            "GLNULL" => { t.glnull = vec![table::pt(f[2]), table::pt(f[3])]; }
            _ => {}
        }
    }
    // the parity check is a scheme constant, read here from the trace of the native verifier
    table::set_npush(t.psrc.len());
    t
}
/// The public part of a trace: chain length and lambda; the public-key data
/// `ker_in` comes from the key (pk::ker_in), not from the trace.
pub fn public_view(t: &Trace, ker_in: &[F], cur: usize) -> Trace {
    Trace { chain: t.chain, ker_in: ker_in.to_vec(), ker_scalar: vec![0; t.ker_scalar.len()],
            gl_lvl: vec![vec![fz(); 16]; cur + 1], gl_curves: vec![one(); 4], ..Default::default() }
}

// ---------------------------------------------------------------- gluing (gluing.py)
fn xdbl_g(cc: &mut Circ, x: W, z: W, a24: W) -> (W, W) {
    let s = cc.add(x, z); let t0 = cc.sqr(s); let d = cc.sub(x, z); let t1 = cc.sqr(d); let t2 = cc.sub(t0, t1);
    let xo = cc.mul(t0, t1); let m = cc.mul(t2, a24); let s2 = cc.add(m, t1); (xo, cc.mul(s2, t2))
}
fn two_torsion(cc: &mut Circ, x: W, z: W, a: W) {
    cc.nonzero(z); let s = cc.add(x, z); let t0 = cc.sqr(s); let d = cc.sub(x, z); let t1 = cc.sqr(d);
    let s01 = cc.add(t0, t1); let e1 = cc.scale(c(2), s01); let d01 = cc.sub(t0, t1); let e2 = cc.mul(d01, a); let e = cc.add(e1, e2);
    cc.prod_zero(x, e);
}
fn symmetric(cc: &mut Circ, p1: (W, W), p2: (W, W)) -> (W, [W; 3], [W; 3], [W; 3]) {
    let ((x1, z1), (x2, z2)) = (p1, p2);
    let r1 = cc.add(x1, z1); let s1 = cc.sub(x1, z1); let r2 = cc.add(x2, z2); let s2 = cc.sub(x2, z2);
    let s2b = cc.mul(r1, s2); let rr1 = cc.scale(fi(), s2b); let rr2_ = cc.mul(r2, s1);
    let c4 = cc.add(rr1, rr2_); let c5 = cc.sub(rr1, rr2_);
    let conds = [s1, r1, s2, r2, c4, c5];
    let pos = (0..6).filter(|&i| is0(&cc.v(conds[i]))).max().unwrap_or(6);
    if cc.wit && std::env::var("ISOZK_GLUE_POS").is_ok() { eprintln!("CIRCPOS {pos}"); }
    // tamper test: claim another position case (ISOZK_GLUE_FORCE=k, first factor only; needs ISOZK_NOCHK)
    static FIRST: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
    let pos = match std::env::var("ISOZK_GLUE_FORCE").ok().and_then(|v| v.parse::<usize>().ok()) {
        Some(k) if cc.wit && FIRST.swap(false, std::sync::atomic::Ordering::SeqCst) => k, _ => pos };
    let bits: Vec<W> = (0..7).map(|i| cc.inp(if pos == i { one() } else { fz() })).collect();
    for &b in &bits { cc.boolean(b); }
    let sb = cc.sum(&bits); let o = cc.konst(one()); cc.equal(sb, o);
    for i in 0..6 { cc.prod_zero(bits[i], conds[i]); }
    for j in 0..6 {
        let mut ws: Vec<W> = bits[..j].to_vec(); ws.push(bits[6]); let pj = cc.sum(&ws);
        let vj = cc.v(conds[j]); let ivj = cc.inp(if is0(&vj) { fz() } else { vj.inv() });
        let m = cc.mul(conds[j], ivj); let l = cc.lin1(one(), m, one().neg()); cc.prod_zero(pj, l);
    }
    let b = &bits;
    let pos01 = cc.add(b[0], b[1]); let odd = cc.sum(&[b[1], b[3], b[5], b[6]]);
    let flg1 = cc.sum(&[b[0], b[3], b[4]]); let flg2 = cc.sum(&[b[1], b[2], b[5]]); let pos45 = cc.add(b[4], b[5]);
    let t1 = cc.select(pos01, x2, x1); let t2 = cc.select(pos01, z2, z1);
    let q1 = cc.sqr(t1); let q2 = cc.sqr(t2);
    let delta = cc.sub(q1, q2); let rr1 = cc.add(q1, q2); let m12 = cc.mul(t1, t2); let rr2 = cc.scale(c(2), m12);
    let g1 = [cc.neg(rr1), rr2, cc.neg(rr2)];
    let nd = cc.neg(delta); let ds = cc.select(odd, delta, nd); let zero_w = cc.konst(fz());
    let g2 = [zero_w, ds, ds];
    let g1n = [cc.select(pos01, g2[0], g1[0]), cc.select(pos01, g2[1], g1[1]), cc.select(pos01, g2[2], g1[2])];
    let g2n = [cc.select(pos01, g1[0], g2[0]), cc.select(pos01, g1[1], g2[1]), cc.select(pos01, g1[2], g2[2])];
    let mut mi = |cc: &mut Circ, x: W, f: W| { let a = cc.scale(fi().neg(), x); let s = cc.scale(fi().add(&fi()), x); let m = cc.mul(f, s); cc.add(a, m) };
    let g3 = [mi(cc, rr2, flg1), mi(cc, rr1, flg2), mi(cc, rr1, flg1)];
    let g2f = [cc.select(pos45, g3[0], g2n[0]), cc.select(pos45, g3[1], g2n[1]), cc.select(pos45, g3[2], g2n[2])];
    let g3f = [cc.select(pos45, g2n[0], g3[0]), cc.select(pos45, g2n[1], g3[1]), cc.select(pos45, g2n[2], g3[2])];
    (delta, g1n, g2f, g3f)
}
fn basis(cc: &mut Circ, k1: [(W, W); 2], k2: [(W, W); 2]) -> [[W; 4]; 4] {
    let (d1, a1, b1, e1) = symmetric(cc, k1[0], k2[0]);
    let (d2, a2, b2, e2) = symmetric(cc, k1[1], k2[1]);
    let d12 = cc.mul(d1, d2);
    let mut row0 = |cc: &mut Circ, i: usize, j: usize| { let m1 = cc.mul(a1[i], a2[j]); let m2 = cc.mul(b1[i], b2[j]); let s = cc.add(m1, m2); let m3 = cc.mul(e1[i], e2[j]); cc.sub(s, m3) };
    let r00 = row0(cc, 0, 0); let m00 = cc.add(d12, r00);
    let m0 = [m00, row0(cc, 0, 1), row0(cc, 1, 0), row0(cc, 1, 1)];
    let mut pm = |cc: &mut Circ, add: bool, x: W, y: W, u: W, v: W| { let a = cc.mul(x, y); let b = cc.mul(u, v); if add { cc.add(a, b) } else { cc.sub(a, b) } };
    let m1 = [pm(cc, true, b2[0], m0[0], b2[2], m0[1]), pm(cc, false, b2[1], m0[0], b2[0], m0[1]),
              pm(cc, true, b2[0], m0[2], b2[2], m0[3]), pm(cc, false, b2[1], m0[2], b2[0], m0[3])];
    let m2 = [pm(cc, true, a1[0], m0[0], a1[2], m0[2]), pm(cc, true, a1[0], m0[1], a1[2], m0[3]),
              pm(cc, false, a1[1], m0[0], a1[0], m0[2]), pm(cc, false, a1[1], m0[1], a1[0], m0[3])];
    let m3 = [pm(cc, true, a1[0], m1[0], a1[2], m1[2]), pm(cc, true, a1[0], m1[1], a1[2], m1[3]),
              pm(cc, false, a1[1], m1[0], a1[0], m1[2]), pm(cc, false, a1[1], m1[1], a1[0], m1[3])];
    let m0f = [cc.mul(m0[0], d12), cc.mul(m0[1], d12), cc.mul(m0[2], d12), cc.mul(m0[3], d12)];
    let m1f = [cc.mul(m1[0], d1), cc.mul(m1[1], d1), cc.mul(m1[2], d1), cc.mul(m1[3], d1)];
    let m2f = [cc.mul(m2[0], d2), cc.mul(m2[1], d2), cc.mul(m2[2], d2), cc.mul(m2[3], d2)];
    [m0f, m1f, m2f, m3]
}
fn apply(cc: &mut Circ, m: &[[W; 4]; 4], p: [W; 4], tnz: bool) -> [W; 4] {
    let cols = if tnz { 4 } else { 3 };
    let mut out = [0; 4];
    for r in 0..4 { let ws: Vec<W> = (0..cols).map(|k| cc.mul(m[r][k], p[k])).collect(); out[r] = cc.sum(&ws); }
    out
}
fn bary(cc: &mut Circ, p: W, q: W, pmq: W) -> (W, W, W) {
    let one_w = cc.one.unwrap();
    let a = cc.add(p, one_w); let b = cc.sub(q, one_w); let t0 = cc.mul(a, b);
    let a2 = cc.sub(p, one_w); let b2 = cc.add(q, one_w); let t1 = cc.mul(a2, b2);
    let lam = cc.add(t1, t0); let mu = cc.sub(t1, t0);
    let t0 = cc.sqr(lam); let t1 = cc.mul(mu, pmq); let t2 = mu;
    let t3 = cc.sqr(t1); let w = cc.mul(t1, t2);
    (cc.add(t3, t0), cc.sub(t3, t0), cc.scale(c(2), w))
}
fn eval_bary(cc: &mut Circ, m: &[[W; 4]; 4], c1: (W, W, W), c2: (W, W, W), aux: [W; 4]) -> [W; 4] {
    let ((u1, v1, w1), (u2, v2, w2)) = (c1, c2);
    let a = cc.mul(u1, u2); let b = cc.mul(v1, v2); let t10 = cc.add(a, b);
    let t1 = [t10, cc.mul(u1, w2), cc.mul(w1, u2), cc.mul(w1, w2)];
    let s1 = cc.add(u1, v1); let s2 = cc.add(u2, v2); let pr = cc.mul(s1, s2); let t20 = cc.sub(pr, t1[0]);
    let t2 = [t20, cc.mul(v1, w2), cc.mul(w1, v2), cc.konst(fz())];
    let ap = apply(cc, m, t1, true); let aa = cc.sq4(ap);
    let bp = apply(cc, m, t2, false); let bb = cc.sq4(bp);
    let d = [cc.sub(aa[0], bb[0]), cc.sub(aa[1], bb[1]), cc.sub(aa[2], bb[2]), cc.sub(aa[3], bb[3])];
    let h = cc.had(d); cc.star(h, aux)
}
fn invert_point_val(p: &[F; 4]) -> [F; 4] {
    let a = p[0].mul(&p[1]); let d = p[2].mul(&p[3]);
    [p[1].mul(&d), p[0].mul(&d), p[3].mul(&a), p[2].mul(&a)]
}
fn proj_inverse(cc: &mut Circ, p: [W; 4], val: [F; 4]) -> [W; 4] {
    let q = [cc.inp(val[0].clone()), cc.inp(val[1].clone()), cc.inp(val[2].clone()), cc.inp(val[3].clone())];
    let k = cc.mul(q[0], p[0]);
    for j in 1..4 { let m = cc.mul(q[j], p[j]); cc.equal(m, k); }
    cc.nonzero(k); q
}
pub struct GlueOut { pub src: Vec<[[W; 4]; 2]>, pub cod: [W; 4], pub x: Vec<Vec<W>>, pub o: Vec<Vec<Option<W>>>, pub a: [W; 2], pub cur: usize,
    /// for the parity check: the change of theta coordinates, the inverse dual null point of the
    /// glued surface, and the points [2^(e+1)] T_1, [2^(e+1)] T_2 of E_chall[2]
    pub m: [[W; 4]; 4], pub ind: [W; 3], pub t2: [(W, W); 2] }
/// A^2 != 4: the Montgomery curve with coefficient A is nonsingular.
pub fn nonsingular(cc: &mut Circ, aw: W) { let a2 = cc.sqr(aw); let d4 = cc.lin1(one(), a2, c(4).neg()); cc.nonzero(d4); }
static NT_RANGE: std::sync::OnceLock<(usize, usize)> = std::sync::OnceLock::new();
/// The PLONK rows of the non-transferability binding, once the prover has built it.
pub fn nt_range() -> Option<(usize, usize)> { NT_RANGE.get().copied() }
fn gluing(cc: &mut Circ, t: &Trace) -> GlueOut {
    let g = &t.gl_curves;
    let av = [g[0].mul(&g[1].inv()), g[2].mul(&g[3].inv())];
    let a = [cc.inp(av[0].clone()), cc.inp(av[1].clone())];
    // both glued curves are nonsingular: A^2 != 4
    for &aw in &a { nonsingular(cc, aw); }
    let i4 = c(4).inv();
    let a24 = [cc.lin1(i4.clone(), a[0], c(2).mul(&i4)), cc.lin1(i4.clone(), a[1], c(2).mul(&i4))];
    let cur = t.gl_lvl.len() - 1;
    let mut x = vec![vec![0; cur + 1]; 4]; let mut o = vec![vec![None; cur + 1]; 4];
    for comp in 0..4 { for k in 0..=cur {
        let l = &t.gl_lvl[k]; x[comp][k] = cc.inp(l[4 * comp].mul(&l[4 * comp + 1].inv()));
        if k > 0 { o[comp][k] = Some(cc.inp(l[4 * comp + 2].mul(&l[4 * comp + 3].inv()))); }
    } }
    let one_w = cc.konst(one()); cc.one = Some(one_w);
    let k8 = [[(x[0][cur], one_w), (x[1][cur], one_w)], [(x[2][cur], one_w), (x[3][cur], one_w)]];
    let mut k4 = [[(0, 0); 2]; 2]; for gg in 0..2 { for f in 0..2 { k4[gg][f] = xdbl_g(cc, k8[gg][f].0, k8[gg][f].1, a24[f]); } }
    let mut k2 = [[(0, 0); 2]; 2]; for gg in 0..2 { for f in 0..2 { k2[gg][f] = xdbl_g(cc, k4[gg][f].0, k4[gg][f].1, a24[f]); } }
    for gg in 0..2 { for f in 0..2 { two_torsion(cc, k2[gg][f].0, k2[gg][f].1, a[f]); } }
    for f in 0..2 { let ((xa, za), (xb, zb)) = (k2[0][f], k2[1][f]); let m1 = cc.mul(xa, zb); let m2 = cc.mul(xb, za); let d = cc.sub(m1, m2); cc.nonzero(d); }
    let m = basis(cc, [k4[0][0], k4[0][1]], [k4[1][0], k4[1][1]]);
    let mut tt = [[0; 4]; 2];
    for gg in 0..2 {
        let ((x1, z1), (x2, z2)) = (k8[gg][0], k8[gg][1]);
        let cp = [cc.mul(x1, x2), cc.mul(x1, z2), cc.mul(x2, z1), cc.mul(z1, z2)];
        let ap = apply(cc, &m, cp, true); let sq = cc.sq4(ap); tt[gg] = cc.had(sq);
    }
    cc.zero(tt[0][3]); cc.zero(tt[1][3]);
    for w in [tt[0][0], tt[1][0], tt[0][1], tt[1][2], tt[0][2]] { cc.nonzero(w); }
    let cod = [cc.mul(tt[0][0], tt[1][0]), cc.mul(tt[0][1], tt[1][0]), cc.mul(tt[0][0], tt[1][2]), cc.konst(fz())];
    let ind = [cc.mul(tt[0][1], tt[1][2]), cod[2], cod[1]];
    let ik1 = cc.mul(tt[0][2], ind[2]); let ik1z = cc.mul(tt[0][0], ind[0]);
    let ik2 = cc.mul(tt[1][1], ind[1]); let ik2y = cc.mul(tt[1][0], ind[0]);
    let (inv_k1, inv_k2) = ([ik1, ik1, ik1z, ik1z], [ik2, ik2y, ik2, ik2y]);
    let cod_h = cc.had(cod);
    let bq = |cc: &mut Circ, comp: usize, k: usize| bary(cc, x[comp][k], x[comp][0], o[comp][k].unwrap());
    let b0 = bq(cc, 0, cur); let b1 = bq(cc, 1, cur); let q00 = eval_bary(cc, &m, b0, b1, inv_k1);
    let b2 = bq(cc, 2, cur); let b3 = bq(cc, 3, cur); let q01 = eval_bary(cc, &m, b2, b3, inv_k2);
    let q0 = [q00, q01];
    let mut inv_phi = [[0; 4]; 2];
    for gg in 0..2 { let vals: [F; 4] = std::array::from_fn(|j| cc.v(q0[gg][j])); inv_phi[gg] = proj_inverse(cc, q0[gg], invert_point_val(&vals)); }
    let mut src = vec![[cc.had(q0[0]), cc.had(q0[1])]];
    for j in 1..cur {
        let b0 = bq(cc, 0, j); let b1 = bq(cc, 1, j); let e0 = eval_bary(cc, &m, b0, b1, inv_phi[0]); let h0 = cc.had(e0);
        let b2 = bq(cc, 2, j); let b3 = bq(cc, 3, j); let e1 = eval_bary(cc, &m, b2, b3, inv_phi[1]); let h1 = cc.had(e1);
        src.push([h0, h1]);
    }
    GlueOut { src, cod: cod_h, x, o, a, cur, m, ind, t2: [k2[0][0], k2[1][0]] }
}

// ---------------------------------------------------------------- ladder (ladder.py)
fn schedule_levels(n: usize) -> Vec<usize> {
    let mut todo = n; let mut expo = vec![0];
    while todo != 1 { let nd = if todo >= 16 { todo / 2 } else { todo - 1 }; expo.push(expo.last().unwrap() + nd); todo -= nd; }
    expo
}
pub enum Cp { Cell(usize, usize), Wire(W) }
fn ladder(cc: &mut Circ, t: &Trace, gl: &GlueOut) -> (Vec<[F; 8]>, Vec<((usize, usize), Cp)>) {
    let expo = schedule_levels(t.chain); let cur = expo.len() - 1;
    let g = &t.gl_curves; let av = [g[0].mul(&g[1].inv()), g[2].mul(&g[3].inv())];
    let mut rows: Vec<[F; 8]> = vec![]; let mut copies = vec![];
    for comp in 0..4 {
        let a = av[comp % 2].clone(); let aw = gl.a[comp % 2];
        let x0 = cc.v(gl.x[comp][0]); let p0 = lift(&a, &x0);
        let xw = gl.x[comp][0]; let yw = cc.inp(p0.1.clone());
        let x2w = cc.sqr(xw); let m1 = cc.mul(x2w, xw); let m2 = cc.mul(aw, x2w); let s = cc.add(m1, m2); let rhs_w = cc.add(s, xw);
        let ys = cc.sqr(yw); cc.equal(ys, rhs_w);
        let base = rows.len(); let mut curp = p0.clone();
        for _ in 0..expo[cur] {
            let (x, y) = curp.clone(); let sq = x.sqr(); let ax = a.mul(&x);
            let num = c(3).mul(&sq).add(&c(2).mul(&ax)).add(&one()); let l = num.mul(&y.add(&y).inv());
            let x2 = l.sqr().sub(&a).sub(&x.add(&x)); let y2 = l.mul(&x.sub(&x2)).sub(&y);
            rows.push([x, y, sq, ax, l, x2.clone(), y2.clone(), a.clone()]); curp = (x2, y2);
        }
        copies.push(((base, 0), Cp::Wire(xw))); copies.push(((base, 1), Cp::Wire(yw)));
        for r in base..base + expo[cur] {
            copies.push(((r, 7), Cp::Wire(aw)));
            if r + 1 < base + expo[cur] { copies.push(((r, 5), Cp::Cell(r + 1, 0))); copies.push(((r, 6), Cp::Cell(r + 1, 1))); }
        }
        for k in 1..=cur {
            let r = base + expo[k] - 1; let (xd, yd) = (rows[r][5].clone(), rows[r][6].clone());
            let xdw = cc.inp(xd.clone()); let ydw = cc.inp(yd.clone());
            copies.push(((r, 5), Cp::Wire(xdw))); copies.push(((r, 6), Cp::Wire(ydw)));
            cc.equal(xdw, gl.x[comp][k]);
            let l = cc.inp(p0.1.neg().sub(&yd).mul(&x0.sub(&xd).inv()));
            let d = cc.sub(xw, xdw); let lm = cc.mul(l, d); let sy = cc.add(yw, ydw); let ny = cc.neg(sy); cc.equal(lm, ny);
            let l2 = cc.sqr(l); let a1 = cc.sub(l2, aw); let a2 = cc.sub(a1, xdw); let xo = cc.sub(a2, xw);
            cc.equal(xo, gl.o[comp][k].unwrap());
        }
    }
    (rows, copies)
}

// ---------------------------------------------------------------- challenge (challenge.py, iso.py)
fn chain_split(n: usize) -> Vec<usize> {
    let (d, q) = (10i64, 8i64); let mut s = vec![0i64; n + 1]; let mut sp = vec![0usize; n + 1];
    for m in 2..=n {
        let mut best = (i64::MAX, 0usize);
        for i in 1..m { let v = (s[i] + s[m - i] + (m - i) as i64 * d + i as i64 * q, i); if v < best { best = v; } }
        s[m] = best.0; sp[m] = best.1;
    }
    sp
}
fn kernel(cc: &mut Circ, a: &F, pp: &(F, F), qp: &(F, F), bits: &[W]) -> W {
    let mut x1 = cc.konst(pp.0.clone()); let mut y1 = cc.konst(pp.1.clone()); let mut qi = qp.clone();
    for &b in bits {
        cc.boolean(b);
        let (xq, yq) = qi.clone(); let (vx, vy) = (cc.v(x1), cc.v(y1));
        let l = cc.inp(yq.sub(&vy).mul(&xq.sub(&vx).inv()));
        cc.gate([xq.clone(), fz(), one(), one().neg(), yq.neg()], Some(l), Some(x1), Some(y1));
        let l2 = cc.sqr(l); let x3 = cc.lin(one(), l2, one().neg(), Some(x1), a.add(&xq).neg());
        let d = cc.sub(x1, x3); let m = cc.mul(l, d); let y3 = cc.sub(m, y1);
        x1 = cc.select(b, x3, x1); y1 = cc.select(b, y3, y1);
        qi = aff_dbl(a, &qi);
    }
    x1
}
fn xisog4(cc: &mut Circ, p: (W, W)) -> ((W, W, W), W) {
    let (x, z) = p; let t1 = cc.sqr(x); let t2 = cc.sqr(z);
    let s = cc.add(t2, t1); let d = cc.sub(t2, t1); let nx = cc.mul(s, d); let nz = cc.sqr(t2);
    let vz = cc.v(nz); let an = cc.inp(cc.v(nx).mul(&vz.inv())); let m = cc.mul(an, nz); cc.equal(m, nx);
    ((cc.scale(c(4), t2), cc.sub(x, z), cc.add(x, z)), an)
}
fn xeval4(cc: &mut Circ, q: (W, W), k: (W, W, W)) -> (W, W) {
    let (x, z) = q; let (k0, k1, k2) = k;
    let t0 = cc.add(x, z); let t1 = cc.sub(x, z); let rx = cc.mul(t0, k1); let rz = cc.mul(t1, k2);
    let tt = cc.mul(t0, t1); let w = cc.mul(tt, k0);
    let s = cc.add(rx, rz); let s1 = cc.sqr(s); let d = cc.sub(rx, rz); let s2 = cc.sqr(d);
    let ws = cc.add(w, s1); let nx = cc.mul(ws, s1); let wd = cc.sub(w, s2); (nx, cc.mul(s2, wd))
}
fn chain4(cc: &mut Circ, a: &F, kx: W, lam: usize) -> W {
    let mut a24 = cc.konst(a.add(&c(2)).mul(&c(4).inv()));
    let n = lam / 2; let sp = chain_split(n); let one_w = cc.konst(one());
    let k2 = xdbl_g(cc, kx, one_w, a24); let k4 = xdbl_g(cc, k2.0, k2.1, a24);
    let mut stack: Vec<((W, W), usize)> = vec![(k4, n)]; let mut first = true;
    while !stack.is_empty() {
        let (mut p, mut m) = *stack.last().unwrap();
        while m > 1 {
            let i = sp[m]; let mut q = p;
            for _ in 0..m - i { let t = xdbl_g(cc, q.0, q.1, a24); q = xdbl_g(cc, t.0, t.1, a24); }
            stack.push((q, i)); p = q; m = i;
        }
        stack.pop();
        if first { let t = xdbl_g(cc, p.0, p.1, a24); cc.nonzero(t.0); first = false; }
        let (k, an) = xisog4(cc, p); a24 = an;
        let old = std::mem::take(&mut stack);
        for (q, mm) in old { let e = xeval4(cc, q, k); stack.push((e, mm - 1)); }
    }
    cc.lin1(c(4), a24, c(2).neg())
}
fn roots_2tors(a0: &F) -> Vec<F> {
    let mut r = vec![fz()]; let disc = a0.sqr().sub(&c(4));
    let s = sqrt_py(&disc); if !eq(&s.sqr(), &disc) { return r; }
    let h = c(2).inv(); r.push(a0.neg().sub(&s).mul(&h)); r.push(a0.neg().add(&s).mul(&h)); r
}
fn iso_find(a0: &F, a1: &F) -> Option<(F, F)> {
    for xt in roots_2tors(a0) {
        let u2 = c(3).mul(&xt.sqr()).add(&c(2).mul(&a0.mul(&xt))).add(&one());
        let u = sqrt_py(&u2); if !eq(&u.sqr(), &u2) { continue; }
        for uu in [u.clone(), u.neg()] {
            if eq(&a1.mul(&uu), &c(3).mul(&xt).add(a0)) {
                let w = sqrt_py(&uu); if !eq(&w.sqr(), &uu) { return None; }
                return Some((xt, w));
            }
        }
    }
    None
}
fn isomorphism(cc: &mut Circ, a0w: W, a1w: W) {
    let (xt_v, w_v) = if cc.wit { iso_find(&cc.v(a0w), &cc.v(a1w)).expect("no isomorphism") } else { (fz(), fz()) };
    let xt = cc.inp(xt_v); let w = cc.inp(w_v);
    let s = cc.sqr(xt); let m = cc.mul(a0w, xt); let s2 = cc.add(s, m); let o = cc.konst(one()); let f = cc.add(s2, o); cc.prod_zero(xt, f);
    let w2 = cc.sqr(w); cc.nonzero(w);
    let s = cc.sqr(xt); let t3 = cc.scale(c(3), s); let m = cc.mul(a0w, xt); let t2 = cc.scale(c(2), m); let sm = cc.add(t3, t2); let o = cc.konst(one()); let fp = cc.add(sm, o);
    let w4 = cc.sqr(w2); cc.equal(w4, fp);
    let l = cc.mul(a1w, w2); let t = cc.scale(c(3), xt); let r = cc.add(t, a0w); cc.equal(l, r);
}
/// The challenge isogeny in tables (default in the path version; ISOZK_CHL=gates keeps it in PLONK gates).
pub fn chl_tables() -> bool { path_mode() && std::env::var("ISOZK_CHL").map(|v| v != "gates").unwrap_or(true) }
fn challenge(cc: &mut Circ, t: &Trace, a1w: W) -> (Vec<W>, Option<(rev::Xq, rev::Fb)>) {
    let v = &t.ker_in; let a = v[0].mul(&v[1].inv());
    let (xp, xq, xd) = (v[2].mul(&v[3].inv()), v[4].mul(&v[5].inv()), v[6].mul(&v[7].inv()));
    let pp = lift(&a, &xp); let mut qp = lift(&a, &xq);
    if !eq(&aff_add(&a, &pp, &(qp.0.clone(), qp.1.neg())).0, &xd) { qp = (qp.0.clone(), qp.1.neg()); }
    let lam = 64 * t.ker_scalar.len();
    let bits: Vec<W> = (0..lam).map(|i| cc.inp(if (t.ker_scalar[i / 64] >> (i % 64)) & 1 == 1 { one() } else { fz() })).collect();
    let timing = cc.wit && std::env::var("ISOZK_TIMING").is_ok();
    if chl_tables() {
        let g0 = cc.gates.len();
        let o = rev::sqi_challenge(cc, &a, &pp, &qp, &bits);
        if cc.wit { assert!(eq(&cc.v(o.kx).mul(&t.ker_out[1]), &t.ker_out[0]), "kernel differs from the verifier"); }
        // the first kernel point of order 4 does not lie above (0, 0)
        let a24 = cc.konst(a.add(&c(2)).mul(&c(4).inv()));
        let d = xdbl_g(cc, o.first.0, o.first.1, a24); cc.nonzero(d.0);
        // the codomain's coefficient in the signature scheme's conventions: -(4 A24 - 2 C24) / C24
        let ci = cc.nonzero(o.c24); let num = cc.lin(c(4).neg(), o.a24, c(2), Some(o.c24), fz()); let a0w = cc.mul(num, ci);
        if cc.wit && std::env::var("ISOZK_CHL_CHECK").is_ok() {
            let mut c2 = Circ::new(true); let kx = c2.inp(cc.v(o.kx)); let r = chain4(&mut c2, &a, kx, lam);
            assert!(eq(&c2.v(r), &cc.v(a0w)), "the table's chain and the scheme's chain differ"); eprintln!("challenge chain: the tables give the coefficient of the scheme's formulas");
        }
        let g1 = cc.gates.len();
        isomorphism(cc, a0w, a1w);
        if timing { eprintln!("challenge isogeny: {} PLONK gates, {} conditional-addition rows, {} x-only rows; isomorphism {} gates", g1 - g0, o.fb.rows.len(), o.xq.rows.len(), cc.gates.len() - g1); }
        return (bits, Some((o.xq, o.fb)));
    }
    let g0 = cc.gates.len();
    let kx = kernel(cc, &a, &pp, &qp, &bits);
    if cc.wit { assert!(eq(&cc.v(kx).mul(&t.ker_out[1]), &t.ker_out[0]), "kernel differs from the verifier"); }
    let g1 = cc.gates.len();
    let a0w = chain4(cc, &a, kx, lam);
    let g2 = cc.gates.len();
    isomorphism(cc, a0w, a1w);
    if timing { eprintln!("challenge isogeny: kernel ladder {} gates, chain of 4-isogenies {}, isomorphism {}", g1 - g0, g2 - g1, cc.gates.len() - g2); }
    (bits, None)
}

// ---------------------------------------------------------------- splitting and hash (splitting.py, hashgadget.py)
/// The path version of the chain (ISOZK_PATH): a sequence of theta null points tied by S(H(X')) ~ H(S(X)), from the
/// product E_chl x E_aux to a product whose first factor is hashed; no kernel points, no evaluation.
pub fn path_mode() -> bool { std::env::var("ISOZK_PATH").is_ok() }
/// The change of coordinates of the splitting, and the test that the result is a product null point.
fn prod_null(cc: &mut Circ, d: [W; 4]) -> [W; 4] {
    let n = [cc.add(d[0], d[2]), cc.add(d[1], d[3]), cc.sub(d[1], d[3]), cc.sub(d[0], d[2])];
    let m01 = cc.mul(n[0], n[1]); let m23 = cc.mul(n[2], n[3]); let pr = cc.mul(m01, m23); cc.nonzero(pr);
    let a = cc.mul(n[0], n[3]); let b = cc.mul(n[1], n[2]); cc.equal(a, b);
    n
}
/// j-invariant from a Montgomery coefficient.
fn j_of_a(cc: &mut Circ, aw: W) -> W {
    let a2 = cc.sqr(aw); let tt = cc.lin1(one(), a2, c(3).neg()); let d4 = cc.lin1(one(), a2, c(4).neg()); cc.nonzero(d4);
    let av = cc.v(aw);
    let j = cc.inp(if cc.wit { jinv(&av) } else { fz() });
    let lhs = cc.mul(j, d4); let t2 = cc.sqr(tt); let t3 = cc.mul(t2, tt); let rhs_w = cc.scale(c(256), t3); cc.equal(lhs, rhs_w);
    j
}
/// j-invariant of the factor of a product null point with null point (u : v), as in the splitting.
fn factor_j(cc: &mut Circ, u: W, v: W) -> W {
    let s0 = cc.sqr(u); let q0 = cc.sqr(s0); let s2 = cc.sqr(v); let q2 = cc.sqr(s2);
    let den = cc.sub(q0, q2); cc.nonzero(den);
    let sm = cc.add(q0, q2); let num = cc.scale(c(2), sm);
    let av = cc.v(num).mul(&cc.v(den).inv()); let aw = cc.inp(av); let m = cc.mul(aw, den); cc.equal(m, num);
    j_of_a(cc, aw)
}
/// Returns the Montgomery coefficients of E_chl and E_aux (wires) and j(E_com').
/// The steps of the path as a uniform table (default; ISOZK_PATH=gates keeps them in PLONK gates): one row per step,
/// columns b (4), b' (4), lambda, with b'_i^2 = lambda c_i(b); b' is wired to the next row's b, the first b and
/// the last b' to the PLONK wires `first` and `last`.
pub struct PathTab { pub rows: Vec<[F; 11]>, pub first: [W; 4], pub last: [W; 4] }
pub fn path_gates() -> bool { std::env::var("ISOZK_PATH").map(|v| v == "gates").unwrap_or(false) }
/// Regular paths (default; ISOZK_PATH_REGULAR=0 drops the test): after the first step, no coordinate of b' vanishes.
pub fn path_regular() -> bool { std::env::var("ISOZK_PATH_REGULAR").map(|v| v != "0").unwrap_or(true) }
/// The quadratic forms of a step: c_0 = sum of b_u^2, c_i = 2 sum over pairs {u, u+i} of b_u b_{u+i}.
pub fn path_forms(b: &[F]) -> [F; 4] {
    let d = |u: usize, v: usize| { let m = b[u].mul(&b[v]); m.add(&m) };
    [b[0].sqr().add(&b[1].sqr()).add(&b[2].sqr()).add(&b[3].sqr()), d(0, 1).add(&d(2, 3)), d(0, 2).add(&d(1, 3)), d(0, 3).add(&d(1, 2))]
}
pub const NG_PA: usize = 6;
/// Columns b (4), b' (4), lambda, m, v; public: the selector of the rows after the first. Constraints:
/// b'_i^2 = lambda c_i(b); m = b'_0 b'_1 b'_2 b'_3; on the selected rows m v = 1.
pub fn gates_pa(w: &[F], p: &[F], e: &mut Vec<F>) {
    let cf = path_forms(&w[0..4]);
    for i in 0..4 { e.push(w[4 + i].sqr().sub(&w[8].mul(&cf[i]))); }
    e.push(w[9].sub(&w[4].mul(&w[5]).mul(&w[6].mul(&w[7]))));
    e.push(p[0].mul(&w[9].mul(&w[10]).sub(&one())));
}
fn path(cc: &mut Circ, t: &Trace) -> ([W; 2], W, Option<PathTab>) {
    let g = &t.gl_curves;
    let av = [g[0].mul(&g[1].inv()), g[2].mul(&g[3].inv())];
    let a = [cc.inp(av[0].clone()), cc.inp(av[1].clone())];
    let wit = cc.wit;
    let zero4 = || -> [F; 4] { std::array::from_fn(|_| fz()) };
    // start: X^0 is a null point of E_chl x E_aux whose vanishing even index is (11,00)
    let x0v: [F; 4] = if wit { t.glnull.first().expect("the path version needs a trace with the GLNULL record").clone() } else { zero4() };
    let mut x: [W; 4] = std::array::from_fn(|i| cc.inp(x0v[i].clone()));
    let n0 = prod_null(cc, x);
    let j1 = factor_j(cc, n0[0], n0[2]); let ja = j_of_a(cc, a[0]); cc.equal(j1, ja);
    let j2 = factor_j(cc, n0[0], n0[1]); let jb = j_of_a(cc, a[1]); cc.equal(j2, jb);
    // the dual null points of the surfaces of the chain
    let mut duals: Vec<[F; 4]> = vec![];
    if wit {
        duals.push(t.glnull[1].clone());
        for cod in &t.cods { duals.push(std::array::from_fn(|i| cod[2][i].inv())); }
        assert_eq!(duals.len(), t.chain, "one null point per step");
    }
    // in dual coordinates the relation reads b'_i^2 = lambda * c_i(b), with c_0 = sum of b_u^2 and
    // c_i = 2 sum over pairs {u, u+i} of b_u b_{u+i}, since H(S(H(b)))_i = 4 sum_u b_u b_{u+i}
    let mut b = cc.had(x);
    let mut ptab: Option<PathTab> = None;
    let mut chl: Option<(rev::Xq, rev::Fb)> = None;
    if !path_gates() {
        let mut rows: Vec<[F; 11]> = vec![]; let reg = path_regular();
        let mut cur: [F; 4] = std::array::from_fn(|i| cc.v(b[i]));
        for j in 0..t.chain {
            let mut nv: [F; 4] = if wit { duals[j].clone() } else { zero4() };
            // negative tests (ISOZK_PATH_TAMPER). 1: another square root at one step; the next row starts from it,
            // and its own step fails. 2: one row starts from 2b instead of b, with lambda / 4: every row holds, the
            // wiring from the row before does not
            let tm = std::env::var("ISOZK_PATH_TAMPER").unwrap_or_default();
            if wit && j == t.chain / 2 && tm == "1" { nv[1] = nv[1].neg(); }
            let scaled = wit && j == t.chain / 2 && tm == "2";
            if scaled { for x in cur.iter_mut() { *x = x.add(x); } }
            let lam = if wit { let cf = path_forms(&cur); let i0 = (0..4).find(|&i| !is0(&cf[i])).expect("null point"); nv[i0].sqr().mul(&cf[i0].inv()) } else { fz() };
            let m = nv[0].mul(&nv[1]).mul(&nv[2].mul(&nv[3])); let mi = if is0(&m) { fz() } else { m.inv() };
            rows.push(std::array::from_fn(|k| if k < 4 { cur[k].clone() } else if k < 8 { nv[k - 4].clone() } else if k == 8 { lam.clone() } else if k == 9 { m.clone() } else { mi.clone() }));
            if wit && std::env::var("ISOZK_NOCHK").is_err() { let mut e = vec![]; let sel = [if reg && j > 0 { one() } else { fz() }]; gates_pa(rows.last().unwrap(), &sel, &mut e); assert!(e.iter().all(is0), "null-point relation or regularity, step {j}"); }
            cur = nv;
        }
        let last: [W; 4] = std::array::from_fn(|i| cc.inp(cur[i].clone()));
        ptab = Some(PathTab { rows, first: b, last });
        b = last;
    } else {
    let mut bsq = cc.sq4(b);
    for j in 0..t.chain {
        let pr = |cc: &mut Circ, u: usize, v: usize| cc.mul(b[u], b[v]);
        let (p01, p23, p02, p13, p03, p12) = (pr(cc, 0, 1), pr(cc, 2, 3), pr(cc, 0, 2), pr(cc, 1, 3), pr(cc, 0, 3), pr(cc, 1, 2));
        let two = c(2);
        let s01 = cc.add(bsq[0], bsq[1]); let s23 = cc.add(bsq[2], bsq[3]);
        let cf = [cc.add(s01, s23), cc.lin(two.clone(), p01, two.clone(), Some(p23), fz()), cc.lin(two.clone(), p02, two.clone(), Some(p13), fz()), cc.lin(two.clone(), p03, two.clone(), Some(p12), fz())];
        let mut bv: [F; 4] = if wit { duals[j].clone() } else { zero4() };
        // negative test: another square root at one step (a valid step, but the rest of the path no longer follows)
        if wit && j == t.chain / 2 && std::env::var("ISOZK_PATH_TAMPER").is_ok() { bv[1] = bv[1].neg(); }
        let lam = if wit { let i0 = (0..4).find(|&i| !is0(&cc.v(cf[i]))).expect("null point"); bv[i0].sqr().mul(&cc.v(cf[i0]).inv()) } else { fz() };
        let lw = cc.inp(lam);
        let nb: [W; 4] = std::array::from_fn(|i| cc.inp(bv[i].clone()));
        let mut nsq = [0; 4];
        for i in 0..4 {
            let tw = cc.mul(lw, cf[i]);
            cc.gate([fz(), fz(), one().neg(), one(), fz()], Some(nb[i]), Some(nb[i]), Some(tw));
            cc.chk(eq(&cc.v(nb[i]).sqr(), &cc.v(tw)), "null-point relation");
            nsq[i] = tw;
        }
        b = nb; bsq = nsq;
    }
    }
    // end: the dual null point of the last surface is, after the change of coordinates, a product null point;
    // this is the single index (00,11), which also gives the parity of the degree
    let n = prod_null(cc, b);
    let jw = factor_j(cc, n[0], n[2]);
    let s1 = cc.sqr(n[1]); let q1 = cc.sqr(s1); let s0 = cc.sqr(n[0]); let q0 = cc.sqr(s0); let d01 = cc.sub(q0, q1); cc.nonzero(d01);
    (a, jw, ptab)
}

fn splitting(cc: &mut Circ, uvals: &[F; 4]) -> ([W; 4], W, [W; 4]) {
    let u = [cc.inp(uvals[0].clone()), cc.inp(uvals[1].clone()), cc.inp(uvals[2].clone()), cc.inp(uvals[3].clone())];
    let dv: [F; 4] = std::array::from_fn(|j| uvals[(j + 1) % 4].mul(&uvals[(j + 2) % 4]).mul(&uvals[(j + 3) % 4]));
    let d = [cc.inp(dv[0].clone()), cc.inp(dv[1].clone()), cc.inp(dv[2].clone()), cc.inp(dv[3].clone())];
    let kap = cc.mul(d[0], u[0]); for j in 1..4 { let m = cc.mul(d[j], u[j]); cc.equal(m, kap); } cc.nonzero(kap);
    let n = [cc.add(d[0], d[2]), cc.add(d[1], d[3]), cc.sub(d[1], d[3]), cc.sub(d[0], d[2])];
    let m01 = cc.mul(n[0], n[1]); let m23 = cc.mul(n[2], n[3]); let pr = cc.mul(m01, m23); cc.nonzero(pr);
    let a = cc.mul(n[0], n[3]); let b = cc.mul(n[1], n[2]); cc.equal(a, b);
    let s0 = cc.sqr(n[0]); let q0 = cc.sqr(s0); let s1 = cc.sqr(n[1]); let q1 = cc.sqr(s1); let s2 = cc.sqr(n[2]); let q2 = cc.sqr(s2);
    let d01 = cc.sub(q0, q1); cc.nonzero(d01);
    let den = cc.sub(q0, q2); cc.nonzero(den);
    let sm = cc.add(q0, q2); let num = cc.scale(c(2), sm);
    let av = cc.v(num).mul(&cc.v(den).inv()); let aw = cc.inp(av.clone()); let m = cc.mul(aw, den); cc.equal(m, num);
    let a2 = cc.sqr(aw); let tt = cc.lin1(one(), a2, c(3).neg()); let d4 = cc.lin1(one(), a2, c(4).neg()); cc.nonzero(d4);
    let j = cc.inp(if cc.wit { jinv(&av) } else { fz() });
    let lhs = cc.mul(j, d4); let t2 = cc.sqr(tt); let t3 = cc.mul(t2, tt); let rhs_w = cc.scale(c(256), t3); cc.equal(lhs, rhs_w);
    (u, j, n)
}
fn fp_bits(x: &Fp<crate::field::lvl::Pr>, n: usize) -> Vec<u64> { let e = x.encode(); (0..n).map(|k| ((e[k / 8] >> (k % 8)) & 1) as u64).collect() }
/// w is in F_p: it equals a sum of Boolean wires times powers of two. (The S-box x^3 is not a permutation
/// of F_{p^2} at levels I and III, so the hash's secret inputs must be kept in F_p.)
/// The bytes of x (as an integer in [0, p)), enough of them to cover p.
fn bytes_of(x: &Fp<crate::field::lvl::Pr>) -> Vec<u64> { let e = x.encode(); (0..NBITS.div_ceil(8)).map(|k| e.get(k).copied().unwrap_or(0) as u64).collect() }
/// sum_k b_k 256^k for byte wires b_k, each checked by the range lookup; the result lies in F_p.
/// sum of b_i 256^i for bytes b_i, each looked up in the range table. One gate per byte: the first is a lookup alone,
/// every other gate looks up its byte and adds it to the running sum (ISOZK_BYTEGATES=2: the earlier form, a lookup
/// gate and an addition gate per byte). With `out`, the sum is that wire (no gate for the equality).
fn bytes_sum(cc: &mut Circ, bv: Vec<u64>, out: Option<W>) -> W {
    let bs: Vec<W> = bv.into_iter().map(|b| cc.inp(c(b))).collect();
    if std::env::var("ISOZK_BYTEGATES").map(|v| v == "2").unwrap_or(false) || bs.len() == 1 {
        for &b in &bs { cc.byte(b); }
        let mut acc = bs[0]; let mut k = one();
        for i in 1..bs.len() { k = k.mul(&c(256)); acc = cc.lin(one(), acc, k.clone(), Some(bs[i]), fz()); }
        if let Some(o) = out { cc.gate([one(), one().neg(), fz(), fz(), fz()], Some(acc), Some(o), None); return o; }
        return acc;
    }
    cc.byte(bs[0]);
    let mut acc = bs[0]; let mut k = one();
    for i in 1..bs.len() {
        k = k.mul(&c(256));
        let nw = match out { Some(o) if i == bs.len() - 1 => o, _ => { let v = cc.v(acc).add(&k.mul(&cc.v(bs[i]))); cc.new_w(v) } };
        cc.gates.push(Gate { q: [k.clone(), one(), one().neg(), fz(), fz()], w: [Some(bs[i]), Some(acc), Some(nw)], lk: true });
        acc = nw;
    }
    acc
}
fn tampered_bytes(cc: &Circ, part: &Fp<crate::field::lvl::Pr>) -> Vec<u64> {
    let mut bv = bytes_of(part);
    // negative test: a 'byte' of 256 + b, compensated in the next one, so that the sum is unchanged
    if cc.wit && std::env::var("ISOZK_LOOKUP_TAMPER").is_ok() && bv[1] > 0 { bv[0] += 256; bv[1] -= 1; }
    bv
}
fn from_bytes(cc: &mut Circ, part: &Fp<crate::field::lvl::Pr>) -> W { let bv = tampered_bytes(cc, part); bytes_sum(cc, bv, None) }
fn in_fp(cc: &mut Circ, w: W) {
    if lookups() { let v = cc.v(w); let bv = tampered_bytes(cc, &v.re); bytes_sum(cc, bv, Some(w)); cc.chk(eq(&v, &v.conjugate()), "in_fp"); return; }
    in_fp_bits(cc, w)
}
/// Range checks by lookups (default) or by bit decompositions (ISOZK_LOOKUP=0).
pub fn lookups() -> bool { std::env::var("ISOZK_LOOKUP").map(|v| v != "0").unwrap_or(true) }
fn in_fp_bits(cc: &mut Circ, w: W) {
    let v = cc.v(w);
    let bits: Vec<W> = fp_bits(&v.re, NBITS).into_iter().map(|b| cc.inp(c(b))).collect();
    for &b in &bits { cc.boolean(b); }
    let mut acc = bits[0];
    for k in 1..bits.len() { acc = cc.lin(one(), acc, pow2(k), Some(bits[k]), fz()); }
    cc.equal(acc, w);
}
fn fp_parts(cc: &mut Circ, w: W) -> [W; 2] {
    let v = cc.v(w); let mut out = [0; 2];
    if lookups() {
        out = [from_bytes(cc, &v.re), from_bytes(cc, &v.im)];
        let l = cc.lin(one(), out[0], fi(), Some(out[1]), fz()); cc.equal(l, w);
        return out;
    }
    for (pi, part) in [&v.re, &v.im].into_iter().enumerate() {
        let bits: Vec<W> = fp_bits(part, NBITS).into_iter().map(|b| cc.inp(c(b))).collect();
        for &b in &bits { cc.boolean(b); }
        let mut acc = bits[0];
        for k in 1..bits.len() { acc = cc.lin(one(), acc, pow2(k), Some(bits[k]), fz()); }
        out[pi] = acc;
    }
    let l = cc.lin(one(), out[0], fi(), Some(out[1]), fz()); cc.equal(l, w);
    out
}
pub struct P2 { pub rf: usize, pub rp: usize, pub rc: Vec<F>, pub d1: Vec<F> }
pub fn load_poseidon2(path: &str) -> P2 {
    let s = std::fs::read_to_string(path).expect("poseidon2 json");
    let num = |key: &str| -> usize { let i = s.find(key).unwrap() + key.len(); s[i..].trim_start_matches([':', ' ', '"']).split(|ch: char| !ch.is_ascii_digit()).next().unwrap().parse().unwrap() };
    let arr = |key: &str| -> Vec<F> { let i = s.find(key).unwrap(); let j = s[i..].find(']').unwrap() + i;
        s[i..j].split('"').filter(|x| x.starts_with("0x")).map(from_be_hex).collect() };
    let p = P2 { rf: num("\"R_F\""), rp: num("\"R_P\""), rc: arr("\"round_constants\""), d1: arr("\"internal_diag_minus_1\"") };
    // the diagonal of the partial rounds, for the hash table's constraints: constants there, since as a public
    // column it would raise the degree of a row by one per round
    let _ = HP_D.set(std::array::from_fn(|i| p.d1[i].clone()));
    p
}
const M4: [[u64; 4]; 4] = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]];
fn lincomb(cc: &mut Circ, co: &[F], ws: &[W], k0: F) -> W {
    let mut acc = cc.lin(co[0].clone(), ws[0], co[1].clone(), Some(ws[1]), k0);
    for (k, &w) in co[2..].iter().zip(&ws[2..]) { acc = cc.lin(one(), acc, k.clone(), Some(w), fz()); }
    acc
}
fn cube(cc: &mut Circ, x: W, k: &F) -> W {
    let y = if is0(k) { x } else { cc.lin1(one(), x, k.clone()) }; let s = cc.sqr(y);
    if crate::field::lvl::ALPHA == 3 { return cc.mul(s, y); }
    let s4 = cc.sqr(s); let s6 = cc.mul(s4, s); cc.mul(s6, y)                       // x^7
}

// ---------------------------------------------------------------- MiMC alternative (ISOZK_HASH=mimc)
/// ISOZK_HASH=mimc replaces every Poseidon2 call by the MiMC-2p/p sponge of the paper (Sec. "The hash"):
/// a Feistel permutation of two elements with 2r rounds x -> x^3, r = ceil(log_3 p), rate and capacity one element,
/// no padding (the input length and domain are in the initial capacity). A 4-element compression call absorbs its
/// first three elements, with the fourth (a domain tag) in the capacity.
pub fn mimc() -> bool { static M: std::sync::OnceLock<bool> = std::sync::OnceLock::new(); *M.get_or_init(|| std::env::var("ISOZK_HASH").map(|v| v == "mimc").unwrap_or(false)) }
pub fn mimc_r() -> usize { match crate::field::lvl::NB { 41 => 206, 64 => 319, 84 => 422, _ => panic!("MiMC rounds") } }
pub fn mimc_rc() -> &'static Vec<F> {
    static RC: std::sync::OnceLock<Vec<F>> = std::sync::OnceLock::new();
    let n = std::env::var("ISOZK_MIMC_ROUNDS").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(2 * mimc_r());
    RC.get_or_init(|| (0..n).map(|i| {
        use sha3::digest::{ExtendableOutput, Update, XofReader};
        let mut h = sha3::Shake256::default(); h.update(b"NACRE-MiMC"); h.update(&(i as u32).to_le_bytes());
        let mut o = vec![0u8; crate::field::NB + 16]; h.finalize_xof().read(&mut o);
        F { re: Fp::decode_reduce(&o), im: Fp::decode_reduce(&[0u8; 8]) }
    }).collect())
}
fn feistel(cc: &mut Circ, mut l: W, mut r: W) -> (W, W) {
    // three gates per round: s = (l + c)^2 = l*l + 2c*l + c^2; u = s*(l + c) = s*l + c*s; l' = r + u
    for c_i in mimc_rc() {
        let lv = cc.v(l); let y = lv.add(c_i);
        let sv = y.sqr(); let s = cc.new_w(sv.clone());
        cc.gate([c_i.add(c_i), fz(), one().neg(), one(), c_i.sqr()], Some(l), Some(l), Some(s));
        let u = cc.new_w(sv.mul(&y));
        cc.gate([c_i.clone(), fz(), one().neg(), one(), fz()], Some(s), Some(l), Some(u));
        let nl = cc.add(r, u); r = l; l = nl;
    }
    (l, r)
}
fn feistel_native(mut l: F, mut r: F) -> (F, F) {
    for c_i in mimc_rc() { let y = l.add(c_i); let nl = r.add(&y.sqr().mul(&y)); r = l; l = nl; }
    (l, r)
}
fn mimc_absorb(cc: &mut Circ, cap: W, elems: &[W]) -> W {
    let z = cc.konst(fz()); let (mut x, mut y) = (z, cap);
    for &e in elems { let xe = cc.add(x, e); let (a, b) = feistel(cc, xe, y); x = a; y = b; }
    x
}
pub fn mimc_absorb_native(cap: F, elems: &[F]) -> F {
    let (mut x, mut y) = (fz(), cap);
    for e in elems { let (a, b) = feistel_native(x.add(e), y); x = a; y = b; }
    x
}
pub const MIMC_COMPRESS: u64 = 3 << 32; pub const MIMC_COMPRESS2: u64 = 2 << 32;
/// The hash as a table (default in the path version; ISOZK_HASHTAB=gates keeps Poseidon2 in PLONK gates).
pub fn hash_tables() -> bool { path_mode() && !mimc() && std::env::var("ISOZK_HASHTAB").map(|v| v != "gates").unwrap_or(true) }
/// Rows of the hash table. A row holds two full rounds, or up to HP_R partial rounds:
///   witness: in (4), out (4), ex (6), and for the S-box x^7 the cubes t (8);
///   full rows: ex_0..3 is the state between the two rounds (ex_4, ex_5 are zero); the first row of a permutation
///     applies the linear layer M4 to `in` before its first round (selector fL instead of fF);
///   partial rows: ex_j is the input of the S-box of round j + 2 (the first one is in_0 + rc_0); with selector g_j
///     the row ends after j + 1 rounds (the last partial row of a permutation may be shorter);
///   public: fF, fL, g (HP_R), round constants (8: four per full round, or one per partial round), the diagonal
///     of the partial rounds (4), and the activity selector. The constraints read the diagonal as constants
///     (HP_D, set with the parameters); its columns only bind it into the statement's digest.
/// Every constraint has degree 3 in the witness and the round constants, times one selector.
pub static HP_D: std::sync::OnceLock<[F; 4]> = std::sync::OnceLock::new();
pub const HP_R: usize = 7;
pub const HP_CUBES: bool = crate::field::lvl::ALPHA == 7;
pub const NC_HP: usize = if HP_CUBES { 22 } else { 14 };
pub const NG_HP: usize = if HP_CUBES { 18 } else { 10 };
pub const NP_HP: usize = 2 + HP_R + 8 + 4;
fn m4v(v: &[F; 4]) -> [F; 4] { std::array::from_fn(|i| (0..4).fold(fz(), |acc, j| acc.add(&c(M4[i][j]).mul(&v[j])))) }
pub fn gates_hp(w: &[F], p: &[F], e: &mut Vec<F>) {
    let (ff, fl) = (&p[0], &p[1]); let g = &p[2..2 + HP_R]; let rc = &p[2 + HP_R..10 + HP_R]; let d = HP_D.get().expect("Poseidon2 parameters not loaded");
    let gp = g.iter().fold(fz(), |a, x| a.add(x)); let fb = ff.add(fl);
    let inp: [F; 4] = std::array::from_fn(|i| w[i].clone()); let ex = &w[8..14];
    let cube = |y: &F| y.sqr().mul(y);
    // the S-box at position k of the row (full rows: 0..3 first round, 4..7 second; partial rows: round k)
    let sbox = |k: usize, y: &F| if HP_CUBES { w[14 + k].sqr().mul(y) } else { cube(y) };
    // full rows: first round from `in` (fF) or from M4 in (fL), second round from ex_0..3
    let lin = m4v(&inp);
    let y1f: [F; 4] = std::array::from_fn(|i| inp[i].add(&rc[i])); let y1l: [F; 4] = std::array::from_fn(|i| lin[i].add(&rc[i]));
    let midf = m4v(&std::array::from_fn(|i| sbox(i, &y1f[i]))); let midl = m4v(&std::array::from_fn(|i| sbox(i, &y1l[i])));
    let y2: [F; 4] = std::array::from_fn(|i| ex[i].add(&rc[4 + i]));
    let full2 = m4v(&std::array::from_fn(|i| sbox(4 + i, &y2[i])));
    // partial rows: HP_R rounds from `in`, the S-box inputs after the first read from ex
    let mut st = inp.clone(); let mut ys: Vec<F> = vec![]; let mut yexp: Vec<F> = vec![]; let mut states: Vec<[F; 4]> = vec![];
    for j in 0..HP_R {
        let y0 = st[0].add(&rc[j]);
        let y = if j == 0 { y0 } else { yexp.push(y0); ex[j - 1].clone() };
        let v = [sbox(j, &y), st[1].clone(), st[2].clone(), st[3].clone()]; ys.push(y);
        let sm = v[0].add(&v[1]).add(&v[2]).add(&v[3]);
        st = std::array::from_fn(|i| sm.add(&d[i].mul(&v[i]))); states.push(st.clone());
    }
    if HP_CUBES { for k in 0..8 {
        let full = if k < 4 { ff.mul(&cube(&y1f[k])).add(&fl.mul(&cube(&y1l[k]))) } else { fb.mul(&cube(&y2[k - 4])) };
        let part = if k < HP_R { gp.mul(&cube(&ys[k])) } else { fz() };
        e.push(w[14 + k].sub(&full).sub(&part));
    } }
    for k in 0..6 {
        let full = if k < 4 { ff.mul(&midf[k]).add(&fl.mul(&midl[k])) } else { fz() };
        let part = if k < HP_R - 1 { gp.mul(&yexp[k]) } else { fz() };
        e.push(ex[k].sub(&full).sub(&part));
    }
    for i in 0..4 {
        let mut x = fb.mul(&full2[i]);
        for j in 0..HP_R { x = x.add(&g[j].mul(&states[j][i])); }
        e.push(w[4 + i].sub(&x));
    }
}
/// One permutation as rows of the hash table: R_F / 2 full rows and ceil(R_P / HP_R) partial rows.
fn permutation_tab(cc: &mut Circ, p: &P2, s0: [W; 4]) -> [W; 4] {
    assert!(p.rf % 4 == 0 && HP_R >= 5 && HP_R <= 7, "hash table: R_F must be a multiple of 4, and the rounds of a partial row fit ex");
    let sb = |x: &F| -> F { pow(x, crate::field::lvl::ALPHA) }; let cube = |y: &F| y.sqr().mul(y);
    let mut s: [F; 4] = std::array::from_fn(|i| cc.v(s0[i]));
    let first = cc.ht.rows.len(); let mut k = 0;
    let mut push = |cc: &mut Circ, row: Vec<F>, pb: Vec<F>| {
        if cc.wit && std::env::var("ISOZK_NOCHK").is_err() { let mut e = vec![]; gates_hp(&row, &pb, &mut e); assert!(e.iter().all(is0), "hash table row"); }
        cc.ht.rows.push(row); cc.ht.pubs.push(pb);
    };
    let full_row = |cc: &mut Circ, s: &mut [F; 4], k: &mut usize, lin: bool, push: &mut dyn FnMut(&mut Circ, Vec<F>, Vec<F>)| {
        let mut pb = vec![fz(); NP_HP]; pb[lin as usize] = one();
        for i in 0..8 { pb[2 + HP_R + i] = p.rc[*k + i].clone(); }
        let a = if lin { m4v(s) } else { s.clone() };
        let y1: [F; 4] = std::array::from_fn(|i| a[i].add(&p.rc[*k + i])); let mid = m4v(&std::array::from_fn(|i| sb(&y1[i])));
        let y2: [F; 4] = std::array::from_fn(|i| mid[i].add(&p.rc[*k + 4 + i])); let o = m4v(&std::array::from_fn(|i| sb(&y2[i])));
        let mut row: Vec<F> = s.iter().chain(o.iter()).chain(mid.iter()).cloned().collect(); row.push(fz()); row.push(fz());
        if HP_CUBES { for y in y1.iter().chain(y2.iter()) { row.push(cube(y)); } }
        push(cc, row, pb); *s = o; *k += 8;
    };
    for q in 0..p.rf / 4 { full_row(cc, &mut s, &mut k, q == 0, &mut push); }
    let mut left = p.rp;
    while left > 0 {
        let r = left.min(HP_R); let mut pb = vec![fz(); NP_HP]; pb[2 + r - 1] = one();
        for i in 0..4 { pb[10 + HP_R + i] = p.d1[i].clone(); }
        // the rounds after the r-th are computed with zero constants and discarded
        let mut st = s.clone(); let mut ys = vec![]; let mut o = s.clone();
        for j in 0..HP_R {
            let rcj = if j < r { p.rc[k + 4 * j].clone() } else { fz() }; pb[2 + HP_R + j] = rcj.clone();
            let y = st[0].add(&rcj); let v = [sb(&y), st[1].clone(), st[2].clone(), st[3].clone()]; ys.push(y);
            let sm = v[0].add(&v[1]).add(&v[2]).add(&v[3]);
            st = std::array::from_fn(|i| sm.add(&p.d1[i].mul(&v[i])));
            if j + 1 == r { o = st.clone(); }
        }
        let mut row: Vec<F> = s.iter().chain(o.iter()).cloned().collect();
        for j in 1..HP_R { row.push(ys[j].clone()); }
        while row.len() < 14 { row.push(fz()); }
        if HP_CUBES { for j in 0..8 { row.push(if j < HP_R { cube(&ys[j]) } else { fz() }); } }
        push(cc, row, pb); s = o; k += 4 * r; left -= r;
    }
    for _ in 0..p.rf / 4 { full_row(cc, &mut s, &mut k, false, &mut push); }
    let out: [W; 4] = std::array::from_fn(|i| cc.inp(s[i].clone()));
    let n = cc.ht.rows.len() - first;
    cc.ht.perms.push((first, n, s0, out));
    out
}
fn permutation(cc: &mut Circ, p: &P2, s0: [W; 4]) -> [W; 4] {
    if cc.ht.on && !mimc() { return permutation_tab(cc, p, s0); }
    if mimc() { let cap = cc.lin1(one(), s0[3], c(MIMC_COMPRESS)); let h = mimc_absorb(cc, cap, &s0[..3]); let z = cc.konst(fz()); return [h, z, z, z]; }
    let me: Vec<Vec<F>> = M4.iter().map(|r| r.iter().map(|&x| c(x)).collect()).collect();
    let ext = |cc: &mut Circ, v: [W; 4]| -> [W; 4] { std::array::from_fn(|i| lincomb(cc, &me[i], &v, fz())) };
    let mut s = ext(cc, s0); let mut k = 0;
    for _ in 0..p.rf / 2 { let cu: [W; 4] = std::array::from_fn(|i| cube(cc, s[i], &p.rc[k + i])); s = ext(cc, cu); k += 4; }
    for _ in 0..p.rp {
        let c0 = cube(cc, s[0], &p.rc[k]); let v = [c0, s[1], s[2], s[3]];
        let sm = lincomb(cc, &[one(), one(), one(), one()], &v, fz());
        s = std::array::from_fn(|i| cc.lin(one(), sm, p.d1[i].clone(), Some(v[i]), fz())); k += 4;
    }
    for _ in 0..p.rf / 2 { let cu: [W; 4] = std::array::from_fn(|i| cube(cc, s[i], &p.rc[k + i])); s = ext(cc, cu); k += 4; }
    s
}
pub fn message_digest(msg: &[u8]) -> F {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut h = sha3::Shake256::default(); h.update(b"IsoZKPPS-msg"); h.update(msg);
    let mut o = vec![0u8; crate::field::NB + 16]; h.finalize_xof().read(&mut o);
    F { re: Fp::decode_reduce(&o), im: Fp::decode_reduce(&[0u8; 8]) }
}
fn hash(cc: &mut Circ, p: &P2, a_pk: &F, jparts: [W; 2], digest: F, lam: usize) -> Vec<W> {
    let re = F { re: a_pk.re.clone(), im: Fp::decode_reduce(&[0u8; 8]) }; let im = F { re: a_pk.im.clone(), im: Fp::decode_reduce(&[0u8; 8]) };
    let e0 = cc.konst(re); let e1 = cc.konst(im); let e4 = cc.konst(digest);
    let out = sponge(cc, p, &[e0, e1, jparts[0], jparts[1], e4], DOM_DIGEST);
    decompose(cc, out, lam)
}
/// Poseidon2 sponge, rate 3, the number of elements in the capacity, padding 1 then 0s.
/// Domain of the challenge sponge, in the capacity element with the input length: a message digest, or attributes.
pub const DOM_DIGEST: u64 = 0; pub const DOM_ATTRS: u64 = 1; pub const DOM_KDF: u64 = 2;
/// Blind issuance (paper, App. "Blind issuance"): the commitment C = H(s, hidden attributes, r_C), under its own domain.
pub const DOM_BLIND: u64 = 3;
/// The sponge computed natively (Poseidon2 only).
pub fn sponge_native(p: &P2, elems: &[F], dom: u64) -> F {
    assert!(!mimc(), "blind issuance: Poseidon2 only");
    let mut s = [fz(), fz(), fz(), c(elems.len() as u64 + (dom << 32))];
    let mut b: Vec<F> = elems.to_vec(); b.push(one()); while b.len() % 3 != 0 { b.push(fz()); }
    for i in (0..b.len()).step_by(3) {
        let t = [s[0].add(&b[i]), s[1].add(&b[i + 1]), s[2].add(&b[i + 2]), s[3].clone()];
        s = permute_native(p, t);
    }
    s[0].clone()
}
/// ISOZK_BLIND=j: blind issuance with j hidden attributes, the first a serial number chosen by the user
/// (ISOZK_SERIAL, hex) that a presentation discloses: a one-show credential with an on-line check.
pub fn blind_hidden() -> Option<Vec<F>> {
    std::env::var("ISOZK_BLIND").ok().and_then(|v| v.parse::<usize>().ok()).map(|j| {
        let ser = std::env::var("ISOZK_SERIAL").unwrap_or_else(|_| "0xc0ffee1234".into());
        let mut h = vec![from_be_hex(&ser)];
        for i in 1..j { h.push(c(5000 + i as u64)); }
        // the key-revealing variant: the second hidden attribute is the MIKE scalar (ISOZK_OFFLINE_KEY=bad: another integer)
        if let (Some(v), Some(ri)) = (keyrev(), nt_mike()) { assert!(j >= 2); h[1] = mike_scalar(&ri); if v == "bad" { h[1] = h[1].add(&c(8)); } }
        h
    })
}
/// ISOZK_OFFLINE_KEY=1, with ISOZK_NT_MIKE, ISOZK_BLIND >= 2 and ISOZK_OFFLINE_C: the off-line one-show credential
/// that reveals the MIKE secret (paper, App. "One-show credentials", the variant that reveals the key). The scalar xi
/// is the second hidden attribute, tied to the scalar of the key generation that the presentation proves; the
/// presentation discloses n = H(xi, rho) and the response c xi + rho.
pub fn keyrev() -> Option<String> { std::env::var("ISOZK_OFFLINE_KEY").ok() }
pub fn mike_scalar(ri: &rev::RevIn) -> F {
    let mut b = vec![0u8; 64.max(ri.x.len())]; for i in 0..ri.e { b[i / 8] |= (rev::bit(&ri.x, i) as u8) << (i % 8); }
    F { re: Fp::decode_reduce(&b), im: Fp::decode_reduce(&[0u8; 8]) }
}
fn wrt_r() -> F { from_be_hex("0x77e57c0de") }
pub const TAG_AON: u64 = 122; pub const TAG_AONK: u64 = 123;
/// Statements without a signature, built by `isozk --stmt <kind>`; hashes are PLONK gates and ranges are bits.
/// "aon": the record of all-or-nothing non-transferability. Public (a1, ct, kappa); witness (s, r) in F_p with
///        a1 = H(s, r), ct = r + G(s, a1), kappa = G'(r, a1).
/// "iss": the issuance proof of blind issuance. Public C; witness (s, hidden attributes, r_C) in F_p with
///        C = H(s, hidden, r_C) and the policy that the second hidden attribute is a year at most 2008 (16-bit range).
/// `tamper` (verifier's side only): 1 changes the first public value, 2 the second, 3 the third.
pub fn small_statement(cc: &mut Circ, p: &P2, kind: &str, tamper: u8) -> Vec<(String, usize)> {
    let wit = cc.wit; let mut rep = vec![]; let g0 = cc.gates.len();
    let sv = from_be_hex("0x5ec2e7"); let rv = from_be_hex("0x2a11d0b1");
    let t = |k: u8, v: F| if !wit && tamper == k { v.add(&one()) } else { v };
    if kind == "aon" {
        let r = rec_make(p, &sv, &[], &rv);
        let pv = Rec { a1: t(1, r.a1), ct: vec![t(2, r.ct[0].clone())], kappa: t(3, r.kappa) };
        rec_statement(cc, p, &pv, if wit { Some((&sv, &[], &rv)) } else { None });
        rep.push((kind.to_string(), cc.gates.len() - g0)); return rep;
    }
    let sw = cc.inp(if wit { sv.clone() } else { fz() }); in_fp_bits(cc, sw);
    match kind {
        "iss" => {
            let hid = vec![c(5001), c(1990), c(5003)];
            let hw: Vec<W> = hid.iter().map(|x| cc.inp(if wit { x.clone() } else { fz() })).collect();
            for w in &hw { in_fp_bits(cc, *w); }
            let rw = cc.inp(if wit { rv.clone() } else { fz() }); in_fp_bits(cc, rw);
            let mut el = vec![sv.clone()]; el.extend(hid.iter().cloned()); el.push(rv.clone());
            let cv = sponge_native(p, &el, DOM_BLIND);
            let mut ew = vec![sw]; ew.extend(hw.iter().cloned()); ew.push(rw);
            let cw = sponge(cc, p, &ew, DOM_BLIND); eq_const(cc, cw, &t(1, cv));
            // policy: 2008 - year in [0, 2^16); the verifier's tamper 2 moves the threshold below the year
            let thr = if !wit && tamper == 2 { c(1980) } else { c(2008) };
            let d = cc.lin1(one().neg(), hw[1], thr); range_bits(cc, d, 16);
        }
        _ => panic!("--stmt aon|iss"),
    }
    rep.push((kind.to_string(), cc.gates.len() - g0)); rep
}
/// The record of all-or-nothing non-transferability (paper, Sec. "Non-transferability"): what the user sends with
/// her request and the issuer publishes. `ct[0]` hides the randomness r of the commitment a1 and, with blind
/// issuance, `ct[i]` the i-th hidden attribute; `kappa` is the key under which the issuer encrypts the credential.
#[derive(Clone)]
pub struct Rec { pub a1: F, pub ct: Vec<F>, pub kappa: F }
/// The pad of the i-th value: G(s, a1) for i = 0, the permutation on (s, a1, i) under the same domain otherwise.
pub fn rec_pad(p: &P2, s: &F, a1: &F, i: usize) -> F { permute_native(p, [s.clone(), a1.clone(), c(i as u64), c(TAG_AON)])[0].clone() }
/// The commitment that a record opens: H(s, r), or H(s, hidden attributes, r) with blind issuance.
pub fn rec_commit(p: &P2, s: &F, hidden: &[F], r: &F) -> F {
    if hidden.is_empty() { return h2_native(p, s, r, TAG_COMMIT); }
    let mut el = vec![s.clone()]; el.extend(hidden.iter().cloned()); el.push(r.clone()); sponge_native(p, &el, DOM_BLIND)
}
/// The user's side: the record values of the credential with secret s, hidden attributes and randomness r.
pub fn rec_make(p: &P2, s: &F, hidden: &[F], r: &F) -> Rec {
    assert!(!mimc(), "records: Poseidon2 only");
    let a1 = rec_commit(p, s, hidden, r);
    let mut ct = vec![r.add(&rec_pad(p, s, &a1, 0))];
    for (i, h) in hidden.iter().enumerate() { ct.push(h.add(&rec_pad(p, s, &a1, i + 1))); }
    Rec { kappa: h2_native(p, r, &a1, TAG_AONK), a1, ct }
}
/// Recover's first half (paper, App. "Consistency and all-or-nothing non-transferability"): from a secret and the
/// public (a1, ct), the hidden attributes, r and the key, or None if the commitment does not open with s.
pub fn rec_open(p: &P2, s: &F, a1: &F, ct: &[F]) -> Option<(Vec<F>, F, F)> {
    let r = ct[0].sub(&rec_pad(p, s, a1, 0));
    let hidden: Vec<F> = (1..ct.len()).map(|i| ct[i].sub(&rec_pad(p, s, a1, i))).collect();
    if !eq(&rec_commit(p, s, &hidden, &r), a1) { return None; }
    let kappa = h2_native(p, &r, a1, TAG_AONK); Some((hidden, r, kappa))
}
/// The statement of the record proof, from the public values alone (the issuer's side) or with the witness
/// (s, hidden attributes, r) in F_p: a1 is their commitment, ct[i] = value_i + pad_i, kappa = G'(r, a1).
pub fn rec_statement(cc: &mut Circ, p: &P2, pv: &Rec, w: Option<(&F, &[F], &F)>) {
    let nh = pv.ct.len() - 1;
    let val = |x: Option<&F>| x.cloned().unwrap_or_else(fz);
    let sw = cc.inp(val(w.map(|x| x.0))); in_fp_bits(cc, sw);
    let hw: Vec<W> = (0..nh).map(|i| { let h = cc.inp(val(w.map(|x| &x.1[i]))); in_fp_bits(cc, h); h }).collect();
    let rw = cc.inp(val(w.map(|x| x.2))); in_fp_bits(cc, rw);
    let a1w = if nh == 0 { h2(cc, p, sw, rw, TAG_COMMIT) } else { let mut e = vec![sw]; e.extend(hw.iter().cloned()); e.push(rw); sponge(cc, p, &e, DOM_BLIND) };
    eq_const(cc, a1w, &pv.a1);
    let g0 = h2(cc, p, sw, a1w, TAG_AON); let c0 = cc.add(rw, g0); eq_const(cc, c0, &pv.ct[0]);
    for i in 0..nh {
        let iw = cc.konst(c(i as u64 + 1)); let tg = cc.konst(c(TAG_AON));
        let g = permutation(cc, p, [sw, a1w, iw, tg])[0]; let ci = cc.add(hw[i], g); eq_const(cc, ci, &pv.ct[i + 1]);
    }
    let kw = h2(cc, p, rw, a1w, TAG_AONK); eq_const(cc, kw, &pv.kappa);
}
/// ISOZK_BSIG=1: the blind signature of the paper (Sec. "Blind signatures and blind issuance"). The signer signs
/// (tau_b, c) with c = H(m, r); the signature on m is a proof for the statement (pk, m) with witness (sigma, c, r).
pub fn bsig() -> bool { std::env::var("ISOZK_BSIG").is_ok() }
pub const TAG_BSIG: u64 = 120;
/// Off-line one-show credentials: the serial number n = H(s, rho).
pub const TAG_SERIAL: u64 = 121;
/// (tau_b, m, r, c) of the mock blind signature; m is the digest of the statement's message.
pub fn mock_bsig(p: &P2) -> (F, F, F, F) {
    let taub = from_be_hex("0xb11d"); let m = message_digest(opts().msg.as_bytes()); let r = from_be_hex("0xb0b5eed");
    let cv = h2_native(p, &m, &r, TAG_BSIG);
    (taub, m, r, cv)
}
/// The vector (tau_b, c) as a message for the signer.
pub fn bsig_message(p: &P2) -> Vec<u8> {
    let (taub, _, _, cv) = mock_bsig(p);
    let mut m = b"IsoZKPPS-attrs".to_vec();
    m.extend_from_slice(&taub.re.encode()); m.extend_from_slice(&cv.re.encode());
    m
}
pub fn sponge(cc: &mut Circ, p: &P2, elems: &[W], dom: u64) -> W {
    if mimc() { let cap = cc.konst(c(elems.len() as u64 + (dom << 32))); return mimc_absorb(cc, cap, elems); }
    let z = cc.konst(fz()); let len = cc.konst(c(elems.len() as u64 + (dom << 32))); let mut s = [z, z, z, len];
    let o = cc.konst(one()); let mut blocks: Vec<W> = elems.to_vec(); blocks.push(o);
    while blocks.len() % 3 != 0 { blocks.push(z); }
    for b in (0..blocks.len()).step_by(3) {
        let a0 = cc.add(s[0], blocks[b]); let a1 = cc.add(s[1], blocks[b + 1]); let a2 = cc.add(s[2], blocks[b + 2]);
        s = permutation(cc, p, [a0, a1, a2, s[3]]);
    }
    s[0]
}
fn decompose(cc: &mut Circ, out: W, lam: usize) -> Vec<W> {
    let bitsv = fp_bits(&cc.v(out).re, NBITS);
    let pre = cc.tie.clone().unwrap_or_default(); assert!(pre.is_empty() || pre.len() == lam);
    let bits: Vec<W> = bitsv.iter().enumerate().map(|(i, &b)| if i < pre.len() { pre[i] } else { cc.inp(c(b)) }).collect();
    for &b in &bits[pre.len()..] { cc.boolean(b); }
    if cc.wit && !pre.is_empty() { let same = (0..lam).all(|i| eq(&cc.v(pre[i]), &c(bitsv[i]))); cc.chk(same, "the challenge's bits are not the hash's"); }
    let mut acc = bits[0]; let mut low = bits[0];
    for i in 1..NBITS { acc = cc.lin(one(), acc, pow2(i), Some(bits[i]), fz()); if i == crate::field::lvl::E2 - 1 { low = acc; } }
    cc.equal(acc, out);
    let (cof, e2) = (crate::field::lvl::COF, crate::field::lvl::E2);
    if cof == 3 {
        cc.prod_zero(bits[NBITS - 1], bits[NBITS - 2]);
        let nb = cc.lin1(one().neg(), bits[NBITS - 2], one()); let flag = cc.mul(bits[NBITS - 1], nb);
        let dlow = cc.lin1(one(), low, pow2(e2).sub(&one()).neg());
        let vd = cc.v(dlow); let iv = cc.inp(if is0(&vd) { fz() } else { vd.inv() });
        let m = cc.mul(dlow, iv); let l = cc.lin1(one(), m, one().neg()); cc.prod_zero(flag, l);
    } else {
        // T = top bits < COF, and if T = COF - 1 the low part is not 2^E2 - 1
        let mut tw = bits[e2];
        for i in e2 + 1..NBITS { tw = cc.lin(one(), tw, pow2(i - e2), Some(bits[i]), fz()); }
        let mut pr = tw;
        for k in 1..cof { let d = cc.lin1(one(), tw, c(k).neg()); pr = cc.mul(pr, d); }
        cc.zero(pr);
        let z = cc.lin1(one(), tw, c(cof - 1).neg()); let vz = cc.v(z); let zi = cc.inp(if is0(&vz) { fz() } else { vz.inv() });
        let zz = cc.mul(z, zi); let flag = cc.lin1(one().neg(), zz, one()); cc.prod_zero(z, flag);
        let dlow = cc.lin1(one(), low, pow2(e2).sub(&one()).neg());
        let vd = cc.v(dlow); let iv = cc.inp(if is0(&vd) { fz() } else { vd.inv() });
        let m = cc.mul(dlow, iv); let l = cc.lin1(one(), m, one().neg()); cc.prod_zero(flag, l);
    }
    bits[..lam].to_vec()
}


// ---------------------------------------------------------------- credentials (paper, Sec. "Hidden messages and credentials")
/// The Poseidon2 permutation computed natively (for public values such as the pseudonym).
pub fn permute_native(p: &P2, mut s: [F; 4]) -> [F; 4] {
    if mimc() { let h = mimc_absorb_native(s[3].add(&c(MIMC_COMPRESS)), &s[..3]); return [h, fz(), fz(), fz()]; }
    let ext = |v: &[F; 4]| -> [F; 4] { std::array::from_fn(|i| (0..4).fold(fz(), |acc, j| acc.add(&c(M4[i][j]).mul(&v[j])))) };
    let sb = |x: &F| -> F { pow(x, crate::field::lvl::ALPHA) };
    let mut k = 0; s = ext(&s);
    for _ in 0..p.rf / 2 { let t: [F; 4] = std::array::from_fn(|i| sb(&s[i].add(&p.rc[k + i]))); s = ext(&t); k += 4; }
    for _ in 0..p.rp {
        let mut v = s.clone(); v[0] = sb(&v[0].add(&p.rc[k]));
        let sm = v.iter().fold(fz(), |a, x| a.add(x));
        s = std::array::from_fn(|i| sm.add(&p.d1[i].mul(&v[i]))); k += 4;
    }
    for _ in 0..p.rf / 2 { let t: [F; 4] = std::array::from_fn(|i| sb(&s[i].add(&p.rc[k + i]))); s = ext(&t); k += 4; }
    s
}
pub const TAG_COMMIT: u64 = 101; pub const TAG_NYM: u64 = 102;
pub const TAG_LEAF: u64 = 103; pub const TAG_NODE: u64 = 104; pub const TAG_KEY: u64 = 105; pub const TAG_S: u64 = 106;
/// Credential revocation: the leaves and nodes of the issuer's tree of valid revocation handles.
pub const TAG_RLEAF: u64 = 107; pub const TAG_RNODE: u64 = 108;
/// Commitment to the user's secret t, fixed in the registry leaf at registration.
pub const TAG_TCOM: u64 = 109;
/// ISOZK_CRL=depth turns on credential revocation: the last attribute is a revocation handle, and a presentation
/// proves that it is a leaf of the issuer's current tree of valid handles, of public root.
pub fn crl_depth() -> Option<usize> { std::env::var("ISOZK_CRL").ok().and_then(|v| v.parse().ok()) }
/// A mock ternary tree of valid handles containing `handle` (the leaves are the handles themselves; a node is one
/// permutation of its three children): two siblings and a position in {0, 1, 2} per level, and the root.
pub fn mock_crl(p: &P2, handle: &F, depth: usize) -> (Vec<[F; 2]>, Vec<u64>, F) {
    let mut st = 0x2545f4914f6cdd1du64;
    let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let zim = Fp::decode_reduce(&[0u8; 8]);
    let fe = |x: u64| F { re: Fp::decode_reduce(&x.to_le_bytes()), im: zim.clone() };
    let node = |a: &F, b: &F, d: &F| permute_native(p, [a.clone(), b.clone(), d.clone(), c(TAG_RNODE)])[0].clone();
    let (mut cur, mut sib, mut pos) = (handle.clone(), vec![], vec![]);
    for _ in 0..depth {
        let (s1, s2) = (fe(rnd()), fe(rnd())); let ps = rnd() % 3;
        cur = match ps { 0 => node(&cur, &s1, &s2), 1 => node(&s1, &cur, &s2), _ => node(&s1, &s2, &cur) };
        sib.push([s1, s2]); pos.push(ps);
    }
    (sib, pos, cur)
}
/// Credential revocation by a denylist: the leaves of the issuer's tree of revoked handles, H(lo, hi), one per
/// pair of consecutive revoked handles in sorted order (with sentinels 0 and 2^64).
pub const TAG_DLEAF: u64 = 110; pub const TAG_DNODE: u64 = 111;
/// Handles and their gaps are integers below 2^DENY_BITS.
pub const DENY_BITS: usize = 64;
/// ISOZK_DENY=depth turns on credential revocation by a denylist: the last attribute is a revocation handle h, and
/// a presentation proves that some leaf H(lo, hi) of the issuer's tree of revoked handles has lo < h < hi.
pub fn deny_depth() -> Option<usize> { std::env::var("ISOZK_DENY").ok().and_then(|v| v.parse().ok()) }
/// A mock denylist leaf around `handle` (lo = h - 5, hi = h + 9; ISOZK_DENY_REVOKED makes lo = h, as for a revoked
/// handle, for which no honest witness exists) and a ternary path of random siblings to the root.
pub fn mock_deny(p: &P2, handle: &F, depth: usize) -> (F, F, Vec<[F; 2]>, Vec<u64>, F) {
    let lo = if std::env::var("ISOZK_DENY_REVOKED").is_ok() { handle.clone() } else { handle.sub(&c(5)) };
    let hi = handle.add(&c(9));
    let mut st = 0x6a09e667f3bcc909u64;
    let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let zim = Fp::decode_reduce(&[0u8; 8]);
    let fe = |x: u64| F { re: Fp::decode_reduce(&x.to_le_bytes()), im: zim.clone() };
    let node = |a: &F, b: &F, d: &F| permute_native(p, [a.clone(), b.clone(), d.clone(), c(TAG_DNODE)])[0].clone();
    let mut cur = h2_native(p, &lo, &hi, TAG_DLEAF);
    let (mut sib, mut pos) = (vec![], vec![]);
    for _ in 0..depth {
        let (s1, s2) = (fe(rnd()), fe(rnd())); let ps = rnd() % 3;
        cur = match ps { 0 => node(&cur, &s1, &s2), 1 => node(&s1, &cur, &s2), _ => node(&s1, &s2, &cur) };
        sib.push([s1, s2]); pos.push(ps);
    }
    (lo, hi, sib, pos, cur)
}
/// d is an integer in [0, 2^b): b boolean wires that sum to d.
fn range_bits(cc: &mut Circ, d: W, b: usize) {
    // whole bytes: by lookups, one gate per byte
    if lookups() && b % 8 == 0 && std::env::var("ISOZK_BYTEGATES").map(|v| v != "2").unwrap_or(true) {
        let dv = cc.v(d); let e = dv.re.encode(); let bv: Vec<u64> = (0..b / 8).map(|k| if cc.wit { e[k] as u64 } else { 0 }).collect();
        bytes_sum(cc, bv, Some(d)); return;
    }
    let dv = cc.v(d); let dint = if cc.wit { fp_bits(&dv.re, b) } else { vec![0; b] };
    let bits: Vec<W> = dint.iter().map(|&x| cc.inp(c(x))).collect();
    for &bb in &bits { cc.boolean(bb); }
    let mut acc = bits[0]; for i in 1..b { acc = cc.lin(one(), acc, pow2(i), Some(bits[i]), fz()); }
    // the same gate as cc.equal, without the prover's assertion when the witness is deliberately wrong
    if std::env::var("ISOZK_DENY_REVOKED").is_ok() { cc.gate([one(), one().neg(), fz(), fz(), fz()], Some(acc), Some(d), None); }
    else { cc.equal(acc, d); }
}
/// Non-transferability data (Sec. "Non-transferability"): a walk of 2-isogenies from E_0 : y^2 = x^3 + x to the
/// user's key curve, given by the x-coordinates of its kernel points, the secret t, and a Merkle path of the
/// key's j-invariant in a registry with public root.
pub struct Nt { pub alphas: Vec<F>, pub t: F, pub rho: F, pub sib: Vec<F>, pub bits: Vec<u64>, pub root: F, pub s: F }
/// Mock non-transferability data, deterministic: a random non-backtracking walk of `len` steps from E_0
/// (the kernel x-coordinate is a root of x^2 + A x + 1, never 0, so the dual's kernel (0, 0) is never taken),
/// a registry of depth `depth` with random siblings.
pub fn mock_nt(p: &P2, len: usize, depth: usize) -> Nt {
    let mut st = 0x9e3779b97f4a7c15u64;
    let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let mut a = fz(); let mut alphas = vec![];
    for _ in 0..len {
        let r = sqrt_py(&a.sqr().sub(&c(4)));
        let al = if rnd() & 1 == 0 { a.neg().add(&r) } else { a.neg().sub(&r) }.mul(&c(2).inv());
        assert!(eq(&al.sqr().add(&a.mul(&al)).add(&one()), &fz()));
        a = c(2).sub(&c(4).mul(&al.sqr())); alphas.push(al);
    }
    let j = jinv(&a);
    let zim = Fp::decode_reduce(&[0u8; 8]);
    let jp = [F { re: j.re.clone(), im: zim.clone() }, F { re: j.im.clone(), im: zim.clone() }];
    let h = |x: &F, y: &F, tag: u64| h2_native(p, x, y, tag);
    let t = from_be_hex("0x7e57"); let rho = from_be_hex("0x5eed");
    let cm = h(&t, &rho, TAG_TCOM);
    let mut cur = permute_native(p, [jp[0].clone(), jp[1].clone(), cm, c(TAG_LEAF)])[0].clone();
    let mut sib = vec![]; let mut bits = vec![];
    for _ in 0..depth {
        let sv = F { re: Fp::decode_reduce(&rnd().to_le_bytes()), im: zim.clone() }; let b = rnd() & 1;
        cur = if b == 1 { h(&sv, &cur, TAG_NODE) } else { h(&cur, &sv, TAG_NODE) };
        sib.push(sv); bits.push(b);
    }
    let s = h(&h(&jp[0], &jp[1], TAG_KEY), &t, TAG_S);
    Nt { alphas, t, rho, sib, bits, root: cur, s }
}
fn nontransfer(cc: &mut Circ, p: &P2, nt: &Nt, wit: bool) -> W {
    // the walk: alpha^2 + A alpha + 1 = 0 and A' = 2 - 4 alpha^2, from A = 0
    let mut a = cc.konst(fz());
    for al in &nt.alphas {
        let aw = cc.inp(if wit { al.clone() } else { fz() });
        let s2 = cc.sqr(aw); let m = cc.mul(a, aw);
        let w = cc.lin(one(), s2, one(), Some(m), one()); cc.zero(w);
        a = cc.lin1(c(4).neg(), s2, c(2));
    }
    // j-invariant of the key curve, j (A^2 - 4) = 256 (A^2 - 3)^3, and its two F_p parts
    let av = cc.v(a);
    let jw = cc.inp(if wit { jinv(&av) } else { fz() });
    let a2 = cc.sqr(a); let d4 = cc.lin1(one(), a2, c(4).neg()); cc.nonzero(d4);
    let t3 = cc.lin1(one(), a2, c(3).neg()); let t2 = cc.sqr(t3); let t3c = cc.mul(t2, t3);
    let lhs = cc.mul(jw, d4); let rhs = cc.scale(c(256), t3c); cc.equal(lhs, rhs);
    let jp = fp_parts(cc, jw);
    // the commitment C = H(t, rho) to the user's secret t, which the registry leaf fixes at registration, so
    // that each registered key has a single secret s (and a single pseudonym per scope)
    let tw = cc.inp(if wit { nt.t.clone() } else { fz() }); in_fp(cc, tw);
    let rw = cc.inp(if wit { nt.rho.clone() } else { fz() }); in_fp(cc, rw);
    let cm = h2(cc, p, tw, rw, TAG_TCOM);
    // membership of (j(E_U), C) in the registry
    let tl = cc.konst(c(TAG_LEAF)); let mut cur = permutation(cc, p, [jp[0], jp[1], cm, tl])[0];
    for (i, sv) in nt.sib.iter().enumerate() {
        let sw = cc.inp(if wit { sv.clone() } else { fz() }); in_fp(cc, sw);
        let bw = cc.inp(c(if wit { nt.bits[i] } else { 0 })); cc.boolean(bw);
        let l = cc.select(bw, sw, cur); let r = cc.select(bw, cur, sw);
        cur = h2(cc, p, l, r, TAG_NODE);
    }
    let root = if !wit && opts().tamper == 5 { nt.root.add(&one()) } else { nt.root.clone() };
    eq_const(cc, cur, &root);
    // the user's secret s = H(H(j_0, j_1), t)
    let kh = h2(cc, p, jp[0], jp[1], TAG_KEY);
    h2(cc, p, kh, tw, TAG_S)
}
/// H(x, y) with a domain-separation tag in the capacity: first output of one permutation.
fn h2(cc: &mut Circ, p: &P2, x: W, y: W, tag: u64) -> W {
    if mimc() { let cap = cc.konst(c(tag + MIMC_COMPRESS2)); return mimc_absorb(cc, cap, &[x, y]); }
    let z = cc.konst(fz()); let t = cc.konst(c(tag)); permutation(cc, p, [x, y, z, t])[0]
}
/// The same natively.
pub fn h2_native(p: &P2, x: &F, y: &F, tag: u64) -> F {
    if mimc() { return mimc_absorb_native(c(tag + MIMC_COMPRESS2), &[x.clone(), y.clone()]); }
    permute_native(p, [x.clone(), y.clone(), fz(), c(tag)])[0].clone()
}
fn eq_const(cc: &mut Circ, a: W, v: &F) {
    cc.gate([one(), fz(), fz(), fz(), v.neg()], Some(a), None, None);
    if cc.wit { assert!(eq(&cc.v(a), v), "disclosed attribute differs"); }
}
pub struct Cred { pub k: usize, pub disclose: Vec<(usize, F)>, pub scope: F, pub nym: F, pub range: (usize, u64, usize), pub offline: Option<(F, F, F)>, pub wrt: Option<F> }
/// Mock credential: k attributes, a_1 = H(s, r); public data the verifier knows.
pub fn mock_cred(p: &P2, k: usize) -> (Cred, Vec<F>, F, F) {
    let rv = from_be_hex("0xa11ce");
    let sv = match nt_params() { Some((len, depth)) => match nt_mike() { Some(ri) => mock_nt_mike(p, &ri, depth).s, None => mock_nt(p, len, depth).s }, None => from_be_hex("0x5ec2e7") };
    let a1 = match blind_hidden() {
        Some(h) => { let mut el = vec![sv.clone()]; el.extend(h.iter().cloned()); el.push(rv.clone()); sponge_native(p, &el, DOM_BLIND) }
        None => h2_native(p, &sv, &rv, TAG_COMMIT),
    };
    let mut attrs = vec![a1];
    let mode = pred_mode();
    for i in 2..=k { attrs.push(if i == 2 { c(if mode == "bool" { 1 } else { 1990 }) } else { c(1000 * i as u64 + 7) }); }
    let scope = from_be_hex("0x5c0be");
    let nym = h2_native(p, &sv, &scope, TAG_NYM);
    // two disclosed attributes when k >= 4; ISOZK_PRED=bool also discloses a_2 = 1 (a boolean such as "over 21")
    let mut disclose = vec![];
    if mode == "bool" && k >= 2 { disclose.push((2, attrs[1].clone())); }
    if k >= 4 { disclose.push((3, attrs[2].clone())); disclose.push((4, attrs[3].clone())); }
    // predicate (ISOZK_PRED=range, the default): a_2 <= 2008, i.e. 2008 - a_2 is a 16-bit integer; index 0: none
    let range = if mode == "range" && k >= 2 { (2, 2008, 16) } else { (0, 0, 0) };
    // ISOZK_OFFLINE_C=<hex>: the off-line one-show credential. The first hidden attribute is rho, uniform and never
    // disclosed; a presentation discloses the serial number n = H(s, rho) and, for the verifier's challenge c, the
    // response t = c s + rho. Two presentations with one serial number and different c give s = (t - t')/(c - c').
    let offline = match (std::env::var("ISOZK_OFFLINE_C").ok(), blind_hidden()) {
        (Some(cv), Some(h)) => {
            let base = match (keyrev(), nt_mike()) { (Some(_), Some(ri)) => mike_scalar(&ri), _ => sv.clone() };
            let ch = from_be_hex(&cv); let t = ch.mul(&base).add(&h[0]); let n = h2_native(p, &base, &h[0], TAG_SERIAL); Some((ch, t, n)) }
        _ => None,
    };
    // ISOZK_WRT=1: the commitment c' = H(s, r') with respect to which the presentation is made
    let wrt = std::env::var("ISOZK_WRT").ok().map(|_| h2_native(p, &sv, &wrt_r(), TAG_COMMIT));
    (Cred { k, disclose, scope, nym, range, offline, wrt }, attrs, sv, rv)
}
/// ISOZK_PRED: "range" (default, a hidden year of birth at most 2008), "bool" (a disclosed boolean attribute a_2 = 1)
/// or "none" (a_2 hidden, no predicate).
pub fn pred_mode() -> String { std::env::var("ISOZK_PRED").unwrap_or_else(|_| "range".into())
}
/// ISOZK_NT_MIKE=<MIKE trace> binds to a MIKE key instead of a walk: the witness is the key's secret scalar, and
/// the circuit computes MIKE's key generation (ISOZK_NT_E, default 322); the registry leaf holds (j_0, j_1^2, C),
/// invariant under the conjugation of j, since MIKE publishes a curve or its conjugate.
pub fn nt_mike() -> Option<rev::RevIn> {
    std::env::var("ISOZK_NT_MIKE").ok().map(|path| { let e = std::env::var("ISOZK_NT_E").ok().and_then(|v| v.parse().ok()).unwrap_or(322); rev::read(&path, e) })
}
/// Mock registry data for a MIKE key: (j_0, j_1^2, C) in a tree of depth `depth`; the key is the trace's.
pub fn mock_nt_mike(p: &P2, ri: &rev::RevIn, depth: usize) -> Nt {
    let mut st = 0x9e3779b97f4a7c15u64;
    let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
    let j = jinv(&ri.a_eph);
    let zim = Fp::decode_reduce(&[0u8; 8]);
    let j0 = F { re: j.re.clone(), im: zim.clone() }; let j1 = F { re: j.im.clone(), im: zim.clone() }; let j1s = j1.sqr();
    let h = |x: &F, y: &F, tag: u64| h2_native(p, x, y, tag);
    let t = from_be_hex("0x7e57"); let rho = from_be_hex("0x5eed");
    let cm = h(&t, &rho, TAG_TCOM);
    let mut cur = permute_native(p, [j0.clone(), j1s.clone(), cm, c(TAG_LEAF)])[0].clone();
    let mut sib = vec![]; let mut bits = vec![];
    for _ in 0..depth {
        let sv = F { re: Fp::decode_reduce(&rnd().to_le_bytes()), im: zim.clone() }; let b = rnd() & 1;
        cur = if b == 1 { h(&sv, &cur, TAG_NODE) } else { h(&cur, &sv, TAG_NODE) };
        sib.push(sv); bits.push(b);
    }
    let s = h(&h(&j0, &j1s, TAG_KEY), &t, TAG_S);
    Nt { alphas: vec![], t, rho, sib, bits, root: cur, s }
}
/// The binding to a MIKE key: key generation from the secret scalar, j of the codomain, its F_p parts, then the
/// registry membership and s = H(H(j_0, j_1^2), t) as for the walk.
fn nontransfer_mike(cc: &mut Circ, p: &P2, nt: &Nt, ri: &rev::RevIn, wit: bool) -> (W, rev::X1, rev::Fb, Vec<W>) {
    let kg = rev::keygen_curve(cc, ri);
    // A = 4 A24 / C24 - 2, as a witness checked by A C24 = 4 A24 - 2 C24
    let (a24v, c24v) = (cc.v(kg.a24), cc.v(kg.c24));
    let a = cc.inp(if wit { c(4).mul(&a24v).mul(&c24v.inv()).sub(&c(2)) } else { fz() });
    let ac = cc.mul(a, kg.c24); let rhs = cc.lin(c(4), kg.a24, c(2).neg(), Some(kg.c24), fz()); cc.equal(ac, rhs);
    let av = cc.v(a);
    let jw = cc.inp(if wit { jinv(&av) } else { fz() });
    let a2 = cc.sqr(a); let d4 = cc.lin1(one(), a2, c(4).neg()); cc.nonzero(d4);
    let t3 = cc.lin1(one(), a2, c(3).neg()); let t2 = cc.sqr(t3); let t3c = cc.mul(t2, t3);
    let lhs = cc.mul(jw, d4); let rr = cc.scale(c(256), t3c); cc.equal(lhs, rr);
    let jp = fp_parts(cc, jw);
    let j1s = cc.sqr(jp[1]);
    let tw = cc.inp(if wit { nt.t.clone() } else { fz() }); in_fp(cc, tw);
    let rw = cc.inp(if wit { nt.rho.clone() } else { fz() }); in_fp(cc, rw);
    let cm = h2(cc, p, tw, rw, TAG_TCOM);
    let tl = cc.konst(c(TAG_LEAF)); let mut cur = permutation(cc, p, [jp[0], j1s, cm, tl])[0];
    for (i, sv) in nt.sib.iter().enumerate() {
        let sw = cc.inp(if wit { sv.clone() } else { fz() }); in_fp(cc, sw);
        let bw = cc.inp(c(if wit { nt.bits[i] } else { 0 })); cc.boolean(bw);
        let l = cc.select(bw, sw, cur); let r = cc.select(bw, cur, sw);
        cur = h2(cc, p, l, r, TAG_NODE);
    }
    let root = if !wit && opts().tamper == 5 { nt.root.add(&one()) } else { nt.root.clone() };
    eq_const(cc, cur, &root);
    let kh = h2(cc, p, jp[0], j1s, TAG_KEY);
    (h2(cc, p, kh, tw, TAG_S), kg.x1, kg.fb, kg.bits)
}
static NT_KG: std::sync::Mutex<Option<(rev::X1, rev::Fb)>> = std::sync::Mutex::new(None);
/// ISOZK_NT=len,depth turns on non-transferability with a walk of `len` steps and a registry of depth `depth`.
pub fn nt_params() -> Option<(usize, usize)> {
    std::env::var("ISOZK_NT").ok().map(|v| { let x: Vec<usize> = v.split(',').map(|t| t.parse().unwrap()).collect(); (x[0], x[1]) })
}
fn credential(cc: &mut Circ, p: &P2, a_pk: &F, jparts: [W; 2], cr: &Cred, attrs: &[F], sv: &F, rv: &F, lam: usize) -> (Vec<W>, usize, Vec<W>) {
    let g0 = cc.gates.len();
    let aw: Vec<W> = (0..cr.k).map(|i| cc.inp(attrs.get(i).cloned().unwrap_or(fz()))).collect();
    let sw = cc.inp(sv.clone()); let rw = cc.inp(rv.clone());
    let mut xi_bits: Option<Vec<W>> = None;
    if let Some((len, depth)) = nt_params() {
        let g1 = cc.gates.len();
        let wit = cc.wit;
        if let Some(ri) = nt_mike() {
            let nt = mock_nt_mike(p, &ri, depth);
            let (sb, x1, fb, kb) = nontransfer_mike(cc, p, &nt, &ri, wit); cc.equal(sw, sb); xi_bits = Some(kb);
            if wit { let _ = NT_RANGE.set((g1, cc.gates.len())); eprintln!("non-transferability: MIKE key generation (e = {}), registry of depth {depth}: {} gates, {} x-only rows, {} addition rows", ri.e, cc.gates.len() - g1, x1.rows.len(), fb.rows.len()); }
            *NT_KG.lock().unwrap() = Some((x1, fb));
        } else {
            let nt = mock_nt(p, len, depth);
            let sb = nontransfer(cc, p, &nt, wit); cc.equal(sw, sb);
            if wit { let _ = NT_RANGE.set((g1, cc.gates.len())); eprintln!("non-transferability: walk of {len} steps, registry of depth {depth}: {} gates", cc.gates.len() - g1); }
        }
    }
    // the secret hash inputs lie in F_p: s, r and every attribute that is neither disclosed (a public
    // constant) nor range-checked (already a sum of bits)
    in_fp(cc, sw); in_fp(cc, rw);
    for i in 1..=cr.k { if cr.range.0 != i && !cr.disclose.iter().any(|(j, _)| *j == i) { in_fp(cc, aw[i - 1]); } }
    // holder binding a_1 = H(s, r) and pseudonym nym = H(s, scope)
    if let Some(h) = blind_hidden() {
        // blind issuance: the signed first attribute is C = H(s, hidden attributes, r_C); the hidden attributes are
        // witnesses, and the first of them, the serial number, is disclosed (verifier's tamper 10: another serial)
        let wit = cc.wit;
        let hw: Vec<W> = h.iter().map(|x| cc.inp(if wit { x.clone() } else { fz() })).collect();
        for w in &hw[1..] { in_fp(cc, *w); }
        let mut el = vec![sw]; el.extend(hw.iter().cloned()); el.push(rw);
        let cm = sponge(cc, p, &el, DOM_BLIND); cc.equal(cm, aw[0]);
        if let Some((ch, t, n)) = &cr.offline {
            // off-line: hw[0] is rho, hidden; n = H(s, rho) and t = c s + rho are disclosed
            in_fp(cc, hw[0]);
            // the secret that a second showing reveals: s, or the MIKE scalar, the sum of the bits of key generation
            let sw = match (keyrev(), &xi_bits) {
                (Some(_), Some(b)) => { let mut acc = b[0]; for k in 1..b.len() { acc = cc.lin(one(), acc, pow2(k), Some(b[k]), fz()); } cc.equal(acc, hw[1]); hw[1] }
                (Some(_), None) => panic!("ISOZK_OFFLINE_KEY needs ISOZK_NT with ISOZK_NT_MIKE"),
                _ => sw };
            let nw = h2(cc, p, sw, hw[0], TAG_SERIAL);
            let np = if !wit && opts().tamper == 10 { n.add(&one()) } else { n.clone() };
            eq_const(cc, nw, &np);
            let tw = cc.lin(ch.clone(), sw, one(), Some(hw[0]), fz());
            let tp = if !wit && opts().tamper == 11 { t.add(&one()) } else { t.clone() };
            eq_const(cc, tw, &tp);
        } else {
            // on-line: hw[0] is the serial number, disclosed
            let ser = if !wit && opts().tamper == 10 { h[0].add(&one()) } else { h[0].clone() };
            eq_const(cc, hw[0], &ser);
        }
    } else {
        let cm = h2(cc, p, sw, rw, TAG_COMMIT); cc.equal(cm, aw[0]);
    }
    // ISOZK_WRT=1: showing with respect to a commitment. The statement contains c' = H(s, r') for the same secret s,
    // such as the holder-binding commitment that the user sends to another issuer (tamper 12: another c').
    if let Some(c2) = &cr.wrt {
        let wit = cc.wit;
        let r2w = cc.inp(if wit { wrt_r() } else { fz() }); in_fp(cc, r2w);
        let c2w = h2(cc, p, sw, r2w, TAG_COMMIT);
        let c2p = if !wit && opts().tamper == 12 { c2.add(&one()) } else { c2.clone() };
        eq_const(cc, c2w, &c2p);
    }
    let sc = cc.konst(cr.scope.clone()); let nym = h2(cc, p, sw, sc, TAG_NYM); eq_const(cc, nym, &cr.nym);
    // disclosed attributes
    for (i, v) in &cr.disclose { eq_const(cc, aw[i - 1], v); }
    // range predicate: T - a_i in [0, 2^b)
    let (ri, t, b) = cr.range;
    if ri > 0 {
    let d = cc.lin1(one().neg(), aw[ri - 1], c(t));
    let dv = cc.v(d); let dint = if cc.wit { fp_bits(&dv.re, b) } else { vec![0; b] };
    let bits: Vec<W> = dint.iter().map(|&x| cc.inp(c(x))).collect();
    for &bb in &bits { cc.boolean(bb); }
    let mut acc = bits[0]; for i in 1..b { acc = cc.lin(one(), acc, pow2(i), Some(bits[i]), fz()); }
    cc.equal(acc, d);
    }
    // the challenge hash over A_pk, j(E_com') and the attributes
    let re = F { re: a_pk.re.clone(), im: Fp::decode_reduce(&[0u8; 8]) }; let im = F { re: a_pk.im.clone(), im: Fp::decode_reduce(&[0u8; 8]) };
    let e0 = cc.konst(re); let e1 = cc.konst(im);
    let mut elems = vec![e0, e1, jparts[0], jparts[1]]; elems.extend(aw.iter().cloned());
    let out = sponge(cc, p, &elems, DOM_ATTRS);
    let bits = decompose(cc, out, lam);
    // credential revocation: the handle a_k is a leaf of the issuer's tree of valid handles
    if let Some(depth) = crl_depth() {
        let g1 = cc.gates.len(); let wit = cc.wit;
        // the mock tree is public data built from the mock credential's handle, so the verifier rebuilds the same root
        let (sib, pos, root) = mock_crl(p, &mock_cred(p, cr.k).1[cr.k - 1], depth);
        let mut cur = aw[cr.k - 1];
        for i in 0..depth {
            let s1 = cc.inp(if wit { sib[i][0].clone() } else { fz() }); in_fp(cc, s1);
            let s2 = cc.inp(if wit { sib[i][1].clone() } else { fz() }); in_fp(cc, s2);
            // one-hot position bits
            let b: Vec<W> = (0..3).map(|t| cc.inp(c(if wit && pos[i] == t { 1 } else { 0 }))).collect();
            for &x in &b { cc.boolean(x); }
            let sm = cc.sum(&b); let sm1 = cc.lin1(one(), sm, one().neg()); cc.zero(sm1);
            // children: (cur, s1, s2), (s1, cur, s2) or (s1, s2, cur)
            let c0 = cc.select(b[0], cur, s1);
            let c2 = cc.select(b[2], cur, s2);
            let m0 = cc.mul(b[0], s1); let m1 = cc.mul(b[1], cur); let m2 = cc.mul(b[2], s2);
            let c1a = cc.add(m0, m1); let c1 = cc.add(c1a, m2);
            let t = cc.konst(c(TAG_RNODE)); cur = permutation(cc, p, [c0, c1, c2, t])[0];
        }
        // the root is public; for the verifier it comes with the statement (tamper 8: another root)
        let root = if !wit && opts().tamper == 8 { root.add(&one()) } else { root };
        eq_const(cc, cur, &root);
        if wit { eprintln!("credential revocation: ternary tree of depth {depth}: {} gates", cc.gates.len() - g1); }
    }
    // credential revocation by a denylist: lo < a_k < hi for a leaf H(lo, hi) of the tree of revoked handles
    if let Some(depth) = deny_depth() {
        let g1 = cc.gates.len(); let wit = cc.wit;
        let (lo, hi, sib, pos, root) = mock_deny(p, &mock_cred(p, cr.k).1[cr.k - 1], depth);
        let lw = cc.inp(if wit { lo } else { fz() }); in_fp(cc, lw);
        let hw = cc.inp(if wit { hi } else { fz() }); in_fp(cc, hw);
        let h = aw[cr.k - 1];
        // h - lo - 1 and hi - h - 1 are in [0, 2^64)
        let d1 = cc.lin(one(), h, one().neg(), Some(lw), one().neg()); range_bits(cc, d1, DENY_BITS);
        let d2 = cc.lin(one(), hw, one().neg(), Some(h), one().neg()); range_bits(cc, d2, DENY_BITS);
        let mut cur = h2(cc, p, lw, hw, TAG_DLEAF);
        for i in 0..depth {
            let s1 = cc.inp(if wit { sib[i][0].clone() } else { fz() }); in_fp(cc, s1);
            let s2 = cc.inp(if wit { sib[i][1].clone() } else { fz() }); in_fp(cc, s2);
            let b: Vec<W> = (0..3).map(|t| cc.inp(c(if wit && pos[i] == t { 1 } else { 0 }))).collect();
            for &x in &b { cc.boolean(x); }
            let sm = cc.sum(&b); let sm1 = cc.lin1(one(), sm, one().neg()); cc.zero(sm1);
            let c0 = cc.select(b[0], cur, s1);
            let c2 = cc.select(b[2], cur, s2);
            let m0 = cc.mul(b[0], s1); let m1 = cc.mul(b[1], cur); let m2 = cc.mul(b[2], s2);
            let c1a = cc.add(m0, m1); let c1 = cc.add(c1a, m2);
            let t = cc.konst(c(TAG_DNODE)); cur = permutation(cc, p, [c0, c1, c2, t])[0];
        }
        // the root is public (tamper 9: another root)
        let root = if !wit && opts().tamper == 9 { root.add(&one()) } else { root };
        eq_const(cc, cur, &root);
        if wit { eprintln!("credential revocation (denylist): ternary tree of depth {depth}: {} gates", cc.gates.len() - g1); }
    }
    (bits, cc.gates.len() - g0, aw)
}

// ---------------------------------------------------------------- all tables (tables.py)
pub fn build(t: &Trace, p2: &P2, wit: bool, path_for_witness: Option<&str>) -> (Vec<Tab>, Vec<u64>, Circ) {
    let n = t.chain;
    let pubd = table::public_data(n);
    let st = step::public_steps(n, &pubd);
    let (ops, sts) = match path_for_witness {
        Some(path) => (table::witness(path).0, step::step_witness(path, &st)),
        None => ((0..table::NCOL).map(|_| vec![fz(); pubd.n]).collect(), (0..step::NC).map(|_| vec![fz(); st.ns]).collect()),
    };
    let mut cc = Circ::new(wit);
    cc.ht.on = hash_tables();
    let pm = path_mode();
    let mut ptab: Option<PathTab> = None;
    let mut chl: Option<(rev::Xq, rev::Fb)> = None;
    #[allow(clippy::type_complexity)]
    let (drows, dcopies, res, cbits, usplit, jw): (Vec<[F; 8]>, Vec<((usize, usize), Cp)>, Vec<((u8, usize, usize), [W; 4])>, Vec<W>, Option<[W; 4]>, W) = if pm {
        let g0 = cc.gates.len();
        let (a, jw, pt) = path(&mut cc, t);
        if wit { eprintln!("path of null points: {} steps, {} PLONK gates{}", t.chain, cc.gates.len() - g0, if pt.is_some() { ", steps in the path table" } else { "" }); }
        ptab = pt;
        let (cbits, ct) = challenge(&mut cc, t, a[0]);
        chl = ct;
        (vec![], vec![], vec![], cbits, None, jw)
    } else {
    let gl = gluing(&mut cc, t);
    let (drows, dcopies) = ladder(&mut cc, t, &gl);
    // gluing outputs: SRC = lambda * point, U0 and V0 projective inverses
    let mut res: Vec<((u8, usize, usize), [W; 4])> = vec![];
    for (j, pair) in gl.src.iter().enumerate() {
        for k in 0..2 {
            let pw = pair[k]; let pv: [F; 4] = std::array::from_fn(|i| cc.v(pw[i]));
            let lam = if wit { let tv = &t.src[&j][k]; match (0..4).find(|&i| !is0(&pv[i])) { Some(i0) => tv[i0].mul(&pv[i0].inv()), None => one() } } else { fz() };
            let lw = cc.inp(lam); cc.nonzero(lw);
            let outp = [cc.mul(lw, pw[0]), cc.mul(lw, pw[1]), cc.mul(lw, pw[2]), cc.mul(lw, pw[3])];
            if wit && std::env::var("ISOZK_NOCHK").is_err() { let tv = &t.src[&j][k]; for i in 0..4 { assert!(eq(&cc.v(outp[i]), &tv[i]), "SRC not a multiple"); } }
            res.push(((0, j, k + 1), outp));
        }
    }
    let u0: [F; 4] = std::array::from_fn(|j| ops[20 + j][0].clone()); let v0: [F; 4] = std::array::from_fn(|j| ops[24 + j][0].clone());
    let uw = proj_inverse(&mut cc, gl.cod, u0); res.push(((2, 0, 0), uw));
    let sq = cc.sq4(gl.cod); let wq = cc.had(sq); let vw = proj_inverse(&mut cc, wq, v0); res.push(((3, 0, 0), vw));
    let (cbits, _) = challenge(&mut cc, t, gl.a[0]);
    let ulast: [F; 4] = if wit { std::array::from_fn(|j| t.cods.last().unwrap()[2][j].clone()) } else { std::array::from_fn(|_| fz()) };
    let (usplit, jw, nsplit) = splitting(&mut cc, &ulast);
    // the parity check (Sec. "Verification with a parity check"): the images of a basis of E_chall[2]
    // under the response's component alpha are nonzero and distinct on E_com'
    let np = table::npush();
    let mut pushed_out: Vec<[W; 4]> = vec![];
    if np > 0 {
        let zw = cc.konst(fz());
        for i in 0..np {
            // GluingEvalSpecial on (P_i, 0): the couple point (x, 0, z, 0), changed to theta coordinates
            let (x, z) = gl.t2[i];
            let ap = apply(&mut cc, &gl.m, [x, zw, z, zw], true); let sq = cc.sq4(ap); let tq = cc.had(sq);
            cc.zero(tq[3]);
            let img = [cc.mul(tq[0], gl.ind[0]), cc.mul(tq[1], gl.ind[1]), cc.mul(tq[2], gl.ind[2]), zw];
            let pw = cc.had(img); let pv: [F; 4] = std::array::from_fn(|k| cc.v(pw[k]));
            let lam = if wit { let tv = &t.psrc[i]; match (0..4).find(|&k| !is0(&pv[k])) { Some(i0) => tv[i0].mul(&pv[i0].inv()), None => one() } } else { fz() };
            let lw = cc.inp(lam); cc.nonzero(lw);
            let outp = [cc.mul(lw, pw[0]), cc.mul(lw, pw[1]), cc.mul(lw, pw[2]), cc.mul(lw, pw[3])];
            if wit && std::env::var("ISOZK_NOCHK").is_err() { let tv = &t.psrc[i]; for k in 0..4 { assert!(eq(&cc.v(outp[k]), &tv[k]), "PSRC not a multiple"); } }
            res.push(((4, i, 0), outp));
            // the final image, read from the operation table (wired below), in product form
            let row = pubd.groups.iter().find(|(key, _)| *key == (5, i, 0)).unwrap().1[0].1;
            let mut fv: [F; 4] = std::array::from_fn(|k| ops[16 + k][row].clone());
            // negative test: replace the image of P_1 by the identity of E_com' x E' (the dual null point)
            // negative test 2: the image of P_2 equal to that of P_1
            if wit && i == 1 && std::env::var("ISOZK_PARITY_TAMPER").map(|v| v == "2").unwrap_or(false) {
                let row0 = pubd.groups.iter().find(|(key, _)| *key == (5, 0, 0)).unwrap().1[0].1;
                fv = std::array::from_fn(|k| ops[16 + k][row0].clone());
            }
            if wit && i == 0 && std::env::var("ISOZK_PARITY_TAMPER").map(|v| v == "1").unwrap_or(false) {
                let uv: [F; 4] = std::array::from_fn(|k| cc.v(usplit[k]));
                fv = std::array::from_fn(|j| uv[(j + 1) % 4].mul(&uv[(j + 2) % 4]).mul(&uv[(j + 3) % 4]));
            }
            let fw = [cc.inp(fv[0].clone()), cc.inp(fv[1].clone()), cc.inp(fv[2].clone()), cc.inp(fv[3].clone())];
            let pp = [cc.add(fw[0], fw[2]), cc.add(fw[1], fw[3]), cc.sub(fw[1], fw[3]), cc.sub(fw[0], fw[2])];
            let l = cc.mul(pp[0], pp[3]); let r = cc.mul(pp[1], pp[2]); cc.equal(l, r);
            // alpha(P_i) != 0: its theta coordinates on E_com', (pp0 : pp2), are not those of the null point (n0 : n2)
            let a = cc.mul(pp[0], nsplit[2]); let b = cc.mul(pp[2], nsplit[0]); let d = cc.sub(a, b); cc.nonzero(d);
            pushed_out.push([pp[0], pp[2], pp[0], pp[2]]);
            res.push(((5, i, 0), fw));
            if i == 1 {
                // alpha(P_1) != alpha(P_2): their theta coordinates on E_com', (pp0 : pp2), are not proportional
                let (u0, u2) = (pushed_out[0][0], pushed_out[0][1]);
                let a = cc.mul(u0, pp[2]); let b = cc.mul(u2, pp[0]); let d = cc.sub(a, b); cc.nonzero(d);
            }
        }
    }
    (drows, dcopies, res, cbits, Some(usplit), jw)
    };
    if opts().tied && std::env::var("ISOZK_TIE").map(|v| v != "equal").unwrap_or(true) { cc.tie = Some(cbits.clone()); }
    let gj = cc.gates.len();
    let jparts = fp_parts(&mut cc, jw);
    let gh = cc.gates.len();
    let v = &t.ker_in; let a_pk = v[0].mul(&v[1].inv());
    let lam = 64 * t.ker_scalar.len();
    let mut cred_aw: Option<Vec<W>> = None;
    match std::env::var("ISOZK_CRED").ok().and_then(|x| x.parse::<usize>().ok()) {
        Some(k) => {
            let (mut cr, attrs, sv, rv) = mock_cred(p2, k);
            // verifier-side statement changes, for the negative tests
            match opts().tamper {
                1 => { if let Some(d) = cr.disclose.last_mut() { d.1 = d.1.add(&one()); } }
                2 => { cr.nym = cr.nym.add(&one()); }
                3 => { cr.scope = cr.scope.add(&one()); }
                4 => { cr.range.1 = 1980; }
                _ => {}
            }
            let (hb, g, aw) = if wit { credential(&mut cc, p2, &a_pk, jparts, &cr, &attrs, &sv, &rv, lam) }
                          else { credential(&mut cc, p2, &a_pk, jparts, &cr, &[], &fz(), &fz(), lam) };
            cred_aw = Some(aw);
            if opts().tied && cc.tie.is_none() { for i in 0..lam { cc.equal(cbits[i], hb[i]); } }
            if wit { eprintln!("credential: {k} attributes, {g} gates (holder binding, pseudonym, {} disclosed, predicate {}, challenge hash)", cr.disclose.len(), if cr.range.0 > 0 { "16-bit range" } else { "none" }); }
        }
        None if bsig() => {
            // blind signature: Verify'(pk, (tau_b, c), sigma) = 1 and c = H(m, r), with m public and r in F_p
            let g1 = cc.gates.len();
            let (taub, mv, rv, _) = mock_bsig(p2);
            let tw = cc.konst(taub); let mw = cc.konst(mv);
            let rw = cc.inp(if wit { rv } else { fz() }); in_fp(&mut cc, rw);
            let cw = h2(&mut cc, p2, mw, rw, TAG_BSIG);
            let re = F { re: a_pk.re.clone(), im: Fp::decode_reduce(&[0u8; 8]) }; let im = F { re: a_pk.im.clone(), im: Fp::decode_reduce(&[0u8; 8]) };
            let e0 = cc.konst(re); let e1 = cc.konst(im);
            let out = sponge(&mut cc, p2, &[e0, e1, jparts[0], jparts[1], tw, cw], DOM_ATTRS);
            let hb = decompose(&mut cc, out, lam);
            if opts().tied && cc.tie.is_none() { for i in 0..lam { cc.equal(cbits[i], hb[i]); } }
            if wit { eprintln!("blind signature: {} gates (commitment c = H(m, r), range of r, challenge hash over (tau_b, c))", cc.gates.len() - g1); }
        }
        None => {
            let o = opts();
            let hb = hash(&mut cc, p2, &a_pk, jparts, message_digest(o.msg.as_bytes()), lam);
            // the modified scheme: the challenge kernel's bits are the hash's (KAT signatures use SHAKE, so untied)
            if o.tied && cc.wit {
                let w = |v: &[W], k: usize| -> u64 { (0..64).fold(0u64, |a, i| a | ((!is0(&cc.v(v[64 * k + i]))) as u64) << i) };
                for k in 0..lam / 64 { if w(&cbits, k) != w(&hb, k) { eprintln!("DEBUG word {k}: chall {:016x} hash {:016x}", w(&cbits, k), w(&hb, k)); } }
            }
            if o.tied && cc.tie.is_none() { for i in 0..lam { cc.equal(cbits[i], hb[i]); } }
        }
    }
    if wit && std::env::var("ISOZK_TIMING").is_ok() { eprintln!("parts of j in F_p: {} gates; hash (or credential) with the tie to the challenge: {}", gh - gj, cc.gates.len() - gh); }
    if wit && !t.com.is_empty() { assert!(eq(&cc.v(jw), &jinv(&t.com[0].mul(&t.com[1].inv()))), "j(E_com') differs from the verifier"); }
    // ---- revocation (ISOZK_REV=<MIKE trace>): an encryption of the attribute a_2 to the manager, in the same statement
    let revo = std::env::var("ISOZK_REV").ok().map(|path| {
        let e: usize = std::env::var("ISOZK_REV_E").ok().and_then(|v| v.parse().ok()).unwrap_or(228);
        let ri = rev::read(&path, e);
        // global revocation encrypts a_2; negative tests: the statement names a_3 (7), or another ciphertext (6)
        let ai = if opts().tamper == 7 { 2 } else { 1 };
        let aw = cred_aw.as_ref().expect("revocation needs the credential mode (ISOZK_CRED)")[ai];
        let attr = cc.v(aw);
        let ct_pub = if wit { None } else { Some(rev_ct().expect("the prover's build sets the ciphertext")).map(|x| if opts().tamper == 6 { x.add(&one()) } else { x }) };
        let mut db = rev::Db { rows: vec![], wires: vec![] };
        let g0 = cc.gates.len();
        let ro = rev::build(&mut cc, &ri, p2, &attr, ct_pub.as_ref(), &mut db, Some(aw));
        if wit { set_rev_ct(ro.ct.clone()); eprintln!("revocation: {} PLONK gates, {} doubling rows, {} x-only rows, {} addition rows", cc.gates.len() - g0, db.rows.len(), ro.x1.rows.len(), ro.fb.rows.len()); }
        let (sc, w) = (ro.sc.clone(), ro.w4.clone());
        (sc, w, db, ro)
    });
    // ---- tables
    let mut drows = drows; let drows_sqi = drows.len();
    if let Some((_, _, db, _)) = &revo { drows.extend(db.rows.iter().cloned()); }
    let big = pubd.n; let nd = drows.len().next_power_of_two().max(512); let np = cc.gates.len().next_power_of_two();
    let act = |m: usize, nn: usize| -> Vec<F> { (0..nn).map(|i| c((i < m) as u64)).collect() };
    let tf = |v: &[u64]| -> Vec<F> { v.iter().map(|&x| c(x)).collect() };
    let dcols: Vec<Vec<F>> = (0..8).map(|k| (0..nd).map(|i| if i < drows.len() { drows[i][k].clone() } else { fz() }).collect()).collect();
    let mut pcols = vec![vec![fz(); np]; 3];
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(w) = g.w[k] { pcols[k][i] = cc.vals[w].clone(); } } }
    let mut psel: Vec<Vec<F>> = (0..5).map(|k| { let mut v: Vec<F> = cc.gates.iter().map(|g| g.q[k].clone()).collect(); v.resize(np, fz()); v }).collect();
    psel.push((0..np).map(|i| c((i < cc.gates.len() && cc.gates[i].lk) as u64)).collect());
    psel.push(act(cc.gates.len(), np));
    // the range table: values 0..255 on the first 256 rows of the doubling table, multiplicities as a witness column
    let mut mult = vec![0u64; 256];
    if cc.wit { for g in &cc.gates { if g.lk { let v = cc.vals[g.w[0].unwrap()].clone(); match (0..256u64).find(|&x| eq(&c(x), &v)) { Some(b) => mult[b as usize] += 1, None => assert!(std::env::var("ISOZK_LOOKUP_TAMPER").is_ok(), "lookup value is not a byte") } } } }
    assert!(nd >= 512, "the doubling table must have room for the range table and its padding");
    let mcol: Vec<F> = (0..nd).map(|i| if i < 256 { c(mult[i]) } else { fz() }).collect();
    let mut dcols = dcols; dcols.push(mcol);
    let tcol: Vec<F> = (0..nd).map(|i| if i < 256 { c(i as u64) } else { fz() }).collect();
    let tsel: Vec<F> = (0..nd).map(|i| c((i < 256) as u64)).collect();
    let ptw = |cols: [usize; 4]| -> Vec<Vec<usize>> { cols.iter().map(|&b| (0..4).map(|j| b + j).collect()).collect() };
    let mut tabs = vec![
        Tab { name: "op".into(), n: big, m: pubd.m, cols: ops, pubcols: vec![tf(&pubd.sig), tf(&pubd.h), act(pubd.m, big)], wired: ptw([0, 16, 20, 24]), pt: vec![true; 4], base: 0, lk: None },
        Tab { name: "st".into(), n: st.ns, m: st.ms, cols: sts, pubcols: vec![tf(&st.hk), tf(&st.pre), tf(&st.vk), act(st.ms, st.ns)], wired: ptw([step::K1, step::K2, step::UU, step::VV]), pt: vec![true; 4], base: 0, lk: None },
        Tab { name: "db".into(), n: nd, m: drows.len(), cols: dcols, pubcols: vec![tcol, tsel, act(drows.len(), nd)], wired: vec![vec![0], vec![1], vec![5], vec![6], vec![7]], pt: vec![false; 5], base: 0, lk: Some(Lk::Table { tcol: 0, mcol: 8, sel: 1 }) },
        Tab { name: "pl".into(), n: np, m: cc.gates.len(), cols: pcols, pubcols: psel, wired: vec![vec![0], vec![1], vec![2]], pt: vec![false; 3], base: 0, lk: Some(Lk::Query { col: 0, sel: 5 }) },
    ];
    // the three wires of a PLONK gate as one group of wired columns (one pair of helper columns instead of three)
    let pl_grouped = pm && std::env::var("ISOZK_GROUPS").map(|v| v != "0").unwrap_or(true);
    if pl_grouped { tabs[3].wired = vec![vec![0, 1, 2]]; tabs[3].pt = vec![true]; }
    // without doubling rows the third table is the range table alone: the multiplicity column and its lookup helper
    if pm && drows.is_empty() && std::env::var("ISOZK_RANGETAB").map(|v| v != "db").unwrap_or(true) {
        let x = &mut tabs[2];
        let mc = x.cols.pop().unwrap(); x.name = "rg".into(); x.cols = vec![mc]; x.wired = vec![]; x.pt = vec![];
        x.lk = Some(Lk::Table { tcol: 0, mcol: 0, sel: 1 });
    }
    if pm { for tb in tabs.iter_mut().take(2) { tb.n = 2; tb.m = 0; for col in tb.cols.iter_mut() { *col = vec![fz(); 2]; } for col in tb.pubcols.iter_mut() { *col = vec![fz(); 2]; } } }
    // revocation tables: o4, s4 (indices 4, 5), x1, fb (6, 7)
    let rev_dom = revo.as_ref().map(|(sc, w, _, ro)| {
        let (t4, dom_rows) = table4::tables(sc, w.as_ref()); tabs.extend(t4);
        let (tx1, tfb) = rev::x1_fb_tabs(ro); tabs.push(tx1); tabs.push(tfb);
        dom_rows
    });
    let nt_kg = NT_KG.lock().unwrap().take();
    let kg_idx = nt_kg.as_ref().map(|(x1, fb)| { let (tx, tf) = rev::kg_tabs(x1, fb); let i = tabs.len(); tabs.push(tx); tabs.push(tf); i });
    let chl_idx = chl.as_ref().map(|(x1, fb)| {
        let (tx, tf) = rev::chl_tabs(x1, fb);
        let i = tabs.len(); tabs.push(tx); tabs.push(tf); i });
    // the hash table: in and out as two wired points
    let hp_idx = (!cc.ht.rows.is_empty()).then(|| {
        let m = cc.ht.rows.len(); let nn = (m + 1).next_power_of_two();
        let cols: Vec<Vec<F>> = (0..NC_HP).map(|k| (0..nn).map(|i| if i < m { cc.ht.rows[i][k].clone() } else { fz() }).collect()).collect();
        let mut pubcols: Vec<Vec<F>> = (0..NP_HP).map(|k| (0..nn).map(|i| if i < m { cc.ht.pubs[i][k].clone() } else { fz() }).collect()).collect();
        pubcols.push(act(m, nn));
        tabs.push(Tab { name: "hp".into(), n: nn, m, cols, pubcols, wired: vec![vec![0, 1, 2, 3], vec![4, 5, 6, 7]], pt: vec![true; 2], base: 0, lk: None });
        tabs.len() - 1
    });
    // the path table: b, b' as two wired points, lambda unwired; at least one padding row
    let pa_idx = ptab.as_ref().map(|pt| {
        let m = pt.rows.len(); let nn = (m + 1).next_power_of_two();
        let cols: Vec<Vec<F>> = (0..11).map(|k| (0..nn).map(|i| if i < m { pt.rows[i][k].clone() } else { fz() }).collect()).collect();
        let reg = path_regular(); let sel: Vec<F> = (0..nn).map(|i| if reg && i > 0 && i < m { one() } else { fz() }).collect();
        tabs.push(Tab { name: "pa".into(), n: nn, m, cols, pubcols: vec![sel, act(m, nn)], wired: vec![vec![0, 1, 2, 3], vec![4, 5, 6, 7]], pt: vec![true; 2], base: 0, lk: None });
        tabs.len() - 1
    });
    // wired columns in groups, in every x-only, conditional-addition and doubling table:
    // X Z K1 K2 | K3 OX OZ, x y b x' | y', x y x' y' | a
    if pl_grouped { for x in tabs.iter_mut() { match x.name.as_str() {
        "x1" => { x.wired = vec![vec![0, 1, 2, 3], vec![4, 10, 11]]; x.pt = vec![true, true]; }
        "xq" => { x.wired = vec![vec![0, 1, 2, 3], vec![4, 11, 12]]; x.pt = vec![true, true]; }
        "fb" => { x.wired = vec![vec![0, 1, 2, 5], vec![6]]; x.pt = vec![true, false]; }
        "db" => { x.wired = vec![vec![0, 1, 5, 6], vec![7]]; x.pt = vec![true, false]; }
        _ => {} } } }
    let mut base = 0; for x in tabs.iter_mut() { x.base = base; base += x.ncell() * x.n; }
    let total = base;
    // ---- union-find over cells
    let mut par: Vec<usize> = (0..total).collect();
    fn find(par: &mut Vec<usize>, mut x: usize) -> usize { while par[x] != x { par[x] = par[par[x]]; x = par[x]; } x }
    let mut union = |par: &mut Vec<usize>, a: usize, b: usize| { let ra = find(par, a); let rb = find(par, b); par[ra] = rb; };
    let cid = |ti: usize, k: usize, i: usize, j: usize| tabs[ti].cid(k, i, j) as usize;
    // the cell of the k-th wired column of a table (in the order of its groups), at row i
    let gc = |ti: usize, k: usize, i: usize| -> usize {
        let mut k = k; for (g, cs) in tabs[ti].wired.iter().enumerate() { if k < cs.len() { return cid(ti, g, i, if tabs[ti].pt[g] { k } else { 0 }); } k -= cs.len(); }
        panic!("wired column out of range") };
    // chain groups: operation-table groups, then the steps
    let mut groups: HashMap<(u8, usize, usize), Vec<(usize, usize, usize)>> = HashMap::new();
    if !pm {
    for (key, cells) in &pubd.groups { groups.insert(*key, cells.iter().map(|&(cn, i)| (0, cn, i)).collect()); }
    let sched = schedule(n); let mut row_of = HashMap::new(); let mut r = 0; let mut steps = vec![];
    for (idx, op) in sched.iter().enumerate() { if op.0 != Kind::Cod { row_of.insert(idx, r); r += 1; } else { steps.push(op.1.clone()); } }
    for (sidx, ins) in steps.iter().enumerate() {
        for (kk, prod) in ins.iter().enumerate() {
            let key = match prod { Prod::Src(j, k) => (0, *j, *k), Prod::Op(q) => (1, row_of[q], 0), Prod::Push(_) => unreachable!() };
            let g = groups.entry(key).or_insert_with(|| match prod { Prod::Op(q) => vec![(0, 1, row_of[q])], _ => vec![] });
            g.push((1, kk, sidx));
        }
        groups.entry((2, sidx + 1, 0)).or_default().push((1, 2, sidx));
        if st.pre[sidx] == 1 { groups.entry((3, sidx + 1, 0)).or_default().push((1, 3, sidx)); }
    }
    for cells in groups.values() { for j in 0..4 { for a in &cells[1..] { union(&mut par, cid(cells[0].0, cells[0].1, cells[0].2, j), cid(a.0, a.1, a.2, j)); } } }
    }
    let mut wcell: HashMap<W, usize> = HashMap::new();
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(w) = g.w[k] {
        let x = gc(3, k, i);
        match wcell.get(&w) { Some(&y) => union(&mut par, x, y), None => { wcell.insert(w, x); } }
    } } }
    if let (Some((x1, fb)), Some(ki)) = (&chl, chl_idx) {
        let mut reg = |par: &mut Vec<usize>, w: W, id: usize| match wcell.get(&w) { Some(&y) => union(par, id, y), None => { wcell.insert(w, id); } };
        for (i, ws) in x1.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(ki, k, i)); } }
        for (i, ws) in fb.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(ki + 1, k, i)); } }
    }
    if let Some(hi) = hp_idx {
        let mut reg = |par: &mut Vec<usize>, w: W, id: usize| match wcell.get(&w) { Some(&y) => union(par, id, y), None => { wcell.insert(w, id); } };
        for (first, rows, win, wout) in &cc.ht.perms {
            let rows = *rows;
            for j in 0..4 {
                reg(&mut par, win[j], cid(hi, 0, *first, j));
                for r in 0..rows - 1 { union(&mut par, cid(hi, 1, first + r, j), cid(hi, 0, first + r + 1, j)); }
                reg(&mut par, wout[j], cid(hi, 1, first + rows - 1, j));
            }
        }
    }
    if let (Some(pt), Some(pi)) = (&ptab, pa_idx) {
        let m = pt.rows.len();
        for j in 0..4 {
            union(&mut par, wcell[&pt.first[j]], cid(pi, 0, 0, j));
            for r in 0..m - 1 { union(&mut par, cid(pi, 1, r, j), cid(pi, 0, r + 1, j)); }
            union(&mut par, wcell[&pt.last[j]], cid(pi, 1, m - 1, j));
        }
    }
    for (key, pw) in &res {
        let c0 = groups[key][0];
        for j in 0..4 { union(&mut par, wcell[&pw[j]], cid(c0.0, c0.1, c0.2, j)); }
    }
    if let Some(usplit) = usplit {
    let c0 = groups[&(2, st.ms, 0)][0];
    for j in 0..4 { union(&mut par, wcell[&usplit[j]], cid(c0.0, c0.1, c0.2, j)); }
    }
    let dmap = |col: usize| match col { 0 => 0, 1 => 1, 5 => 2, 6 => 3, _ => 4 };
    for ((row, col), b) in &dcopies {
        let xa = gc(2, dmap(*col), *row);
        let xb = match b { Cp::Cell(r2, c2) => gc(2, dmap(*c2), *r2), Cp::Wire(w) => wcell[w] };
        union(&mut par, xa, xb);
    }
    if let (Some((sc, _, db, ro)), Some(dom_rows)) = (&revo, &rev_dom) {
        let mut reg = |par: &mut Vec<usize>, w: W, id: usize| match wcell.get(&w) { Some(&y) => union(par, id, y), None => { wcell.insert(w, id); } };
        for (i, ws) in db.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(2, k, drows_sqi + i)); } }
        for (i, ws) in ro.x1.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(6, k, i)); } }
        for (i, ws) in ro.fb.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(7, k, i)); } }
        let cell4 = |t: usize, col: usize, row: usize, j: usize| table4::cell(&tabs, t + 4, col, row, j);
        let wr = table4::wiring(sc, dom_rows);
        for (a, b) in &wr.pairs { for j in 0..16 { union(&mut par, cell4(a.0, a.1, a.2, j), cell4(b.0, b.1, b.2, j)); } }
        let wc = |w: W| -> usize { *wcell.get(&w).expect("revocation wire without a cell") };
        for (gi, uses) in wr.glue_uses.iter().enumerate() { for u in uses { for j in 0..16 { union(&mut par, wc(ro.glue.out[gi][j]), cell4(u.0, u.1, u.2, j)); } } }
        let n0 = wr.null0; for j in 0..16 { union(&mut par, wc(ro.glue.null[j]), cell4(n0.0, n0.1, n0.2, j)); }
        let nl = wr.null_last; for j in [0, 3, 5, 6, 9, 15] { union(&mut par, wc(ro.null_last[j]), cell4(nl.0, nl.1, nl.2, j)); }
    }
    if let (Some((x1, fb)), Some(ki)) = (&nt_kg, kg_idx) {
        let mut reg = |par: &mut Vec<usize>, w: W, id: usize| match wcell.get(&w) { Some(&y) => union(par, id, y), None => { wcell.insert(w, id); } };
        for (i, ws) in x1.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(ki, k, i)); } }
        for (i, ws) in fb.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, gc(ki + 1, k, i)); } }
    }
    let mut classes: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for x in 0..total { let r = find(&mut par, x); classes.entry(r).or_default().push(x); }
    let mut perm: Vec<u64> = (0..total as u64).collect();
    for cl in classes.values() { for t in 0..cl.len() { perm[cl[t]] = cl[(t + 1) % cl.len()] as u64; } }
    (tabs, perm, cc)
}

/// The mock credential's attribute vector as a message for the signer (p2chl::ATTR_TAG || a_1 || ... || a_k).
pub fn cred_message(p: &P2, k: usize) -> Vec<u8> {
    let (_, attrs, _, _) = mock_cred(p, k);
    let mut m = b"IsoZKPPS-attrs".to_vec();
    for a in &attrs { m.extend_from_slice(&a.re.encode()); }
    m
}

static REV_CT: std::sync::Mutex<Option<F>> = std::sync::Mutex::new(None);
fn set_rev_ct(x: F) { *REV_CT.lock().unwrap() = Some(x); }
fn rev_ct() -> Option<F> { REV_CT.lock().unwrap().clone() }
