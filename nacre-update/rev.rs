//! The revocation statement: MIKE encryption of an attribute to the manager's key, as one proof.
//! Public: the starting curve E0 and its basis, the manager's curve E_M and its basis, the ephemeral key
//! A_eph and the ciphertext ct. Witness: the ephemeral scalar x and the attribute.
//!   keygen:  K = P0 + [x]Q0 on E0, the 4-isogeny chain from K, A_eph among the Montgomery coefficients of the
//!            codomain (the verifier checks natively that A_eph is the canonical one);
//!   shared:  [n]P, [n]Q on E_M (n = (x-1)/2), the 1-dimensional strategy (doubling table), the gluing (PLONK),
//!            the dimension-4 chain (tables o4, s4), the invariants of its codomain, and ct = attr + KDF(invariants).
//! Values of F_p2 on the E_M side carry their conjugates (pairs of wires), as the gluing needs them.
use crate::circuit::{aff_add, aff_dbl, from_be_hex, sqrt_py, sponge, Circ, P2, W, DOM_KDF};
use crate::field::*;
use crate::gl4::{self, J, Z};
use crate::piop3::Tab;
use crate::table4;
use std::collections::{BTreeMap, HashMap};

fn fp2_hex(s: &str) -> F { let (a, b) = s.split_once(':').unwrap(); from_be_hex(a).add(&F::i_element().mul(&from_be_hex(b))) }
fn list(s: &str) -> Vec<F> { s.split(',').map(fp2_hex).collect() }
fn conj(x: &F) -> F { x.conjugate() }
fn is0(x: &F) -> bool { eq(x, &zero()) }

pub struct RevIn { pub a0: F, pub p0: (F, F), pub q0: (F, F), pub x: Vec<u8>, pub a_eph: F,
    pub am: F, pub a24m: F, pub pm: (F, F), pub qm: (F, F), pub inv: Vec<F>, pub e: usize }

fn affine(x: &F, y: &F, z: &F) -> (F, F) { let zi = z.inv(); let z2 = zi.sqr(); (x.mul(&z2), y.mul(&z2.mul(&zi))) }
fn on_curve(a: &F, p: &(F, F)) -> bool { eq(&p.1.sqr(), &p.0.sqr().mul(&p.0.add(a)).add(&p.0)) }
fn neg(p: &(F, F)) -> (F, F) { (p.0.clone(), p.1.neg()) }

pub fn read(path: &str, e: usize) -> RevIn {
    let text = std::fs::read_to_string(path).expect("trace");
    let first = |k: &str| -> String { text.lines().find(|l| l.starts_with(&format!("{k} "))).unwrap_or_else(|| panic!("no {k} record")).split_whitespace().nth(1).unwrap().to_string() };
    let kg = list(&first("KG_IN")); let a0 = kg[0].clone();
    let x_of = |i: usize| kg[2 + 2 * i].mul(&kg[3 + 2 * i].inv());
    let (xp, xq, xpq) = (x_of(0), x_of(1), x_of(2));
    let rhs = |x: &F| x.sqr().mul(&x.add(&a0)).add(x);
    let p0 = (xp.clone(), sqrt_py(&rhs(&xp))); let mut q0 = (xq.clone(), sqrt_py(&rhs(&xq)));
    if !eq(&aff_add(&a0, &p0, &neg(&q0)).0, &xpq) { q0 = neg(&q0); }
    assert!(eq(&aff_add(&a0, &p0, &neg(&q0)).0, &xpq), "E0 basis: x(P - Q)");
    let x = hex::decode(first("KG_SCALAR")).unwrap();
    assert_eq!(x, hex::decode(first("SS_SCALAR")).unwrap(), "keygen and shared secret use one scalar");
    let a_eph = list(&first("KG_PK"))[0].clone();
    let ss = list(&first("SS_BASIS"));
    let (pm, qm) = (affine(&ss[2], &ss[3], &ss[4]), affine(&ss[5], &ss[6], &ss[7]));
    assert!(on_curve(&ss[0], &pm) && on_curve(&ss[0], &qm) && on_curve(&a0, &p0) && on_curve(&a0, &q0));
    let inv = first("SS_INV").split(',').map(from_be_hex).collect();
    RevIn { a0, p0, q0, x, a_eph, am: ss[0].clone(), a24m: ss[1].clone(), pm, qm, inv, e }
}
/// The mock label L of the presentation (a digest of its revocation conditions, in F_p).
pub const LABEL: u64 = 0x1abe1;
pub fn bit(x: &[u8], i: usize) -> u64 { ((x[i / 8] >> (i % 8)) & 1) as u64 }

/// Affine doublings in their own table (as the doubling table of the signature: x, y, x^2, a x, lambda, x', y', a).
pub struct Db { pub rows: Vec<[F; 8]>, pub wires: Vec<[W; 5]> }

/// Rows of the x-only table (keygen chain): X Z K1 K2 K3 M1..M5 OX OZ, selector (1 doubling, 0 4-isogeny evaluation);
/// wired: X Z K1 K2 K3 OX OZ.
pub struct X1 { pub rows: Vec<[F; 12]>, pub sig: Vec<u64>, pub wires: Vec<[W; 7]> }
/// Rows of the conditional-addition table: x y b idx l x' y', public xq yq a; wired: x y b x' y'.
pub struct Fb { pub rows: Vec<[F; 7]>, pub pubs: Vec<[F; 3]>, pub wires: Vec<[W; 5]> }
pub fn gates_x1(w: &[F], p: &[F], e: &mut Vec<F>) {
    let (x, z, k1, k2, k3, m1, m2, m3, m4, m5, ox, oz) = (&w[0], &w[1], &w[2], &w[3], &w[4], &w[5], &w[6], &w[7], &w[8], &w[9], &w[10], &w[11]);
    let s = &p[0]; let ns = one().sub(s);
    let (pz, mz) = (x.add(z), x.sub(z));
    e.push(m1.sub(&s.mul(&pz.sqr())).sub(&ns.mul(&pz.mul(k2))));
    e.push(m2.sub(&s.mul(&mz.sqr())).sub(&ns.mul(&mz.mul(k3))));
    e.push(m3.sub(&s.mul(&m2.mul(k2))).sub(&ns.mul(&pz.mul(&mz).mul(k1))));
    e.push(ns.mul(&m4.sub(&m1.add(m2).sqr()))); e.push(ns.mul(&m5.sub(&m1.sub(m2).sqr())));
    let t2 = m1.sub(m2);
    e.push(ox.sub(&s.mul(&m1.mul(m3))).sub(&ns.mul(&m3.add(m4).mul(m4))));
    e.push(oz.sub(&s.mul(&t2.mul(k1).add(m3).mul(&t2))).sub(&ns.mul(&m5.sub(m3).mul(m5))));
}
pub const NG_X1: usize = 7;
/// The coefficients of the 4-isogeny with kernel point (x : z), (4 z^2, x - z, x + z), and its codomain
/// (A24 : C24) = (16 x^4 : 16 z^4), in 6 gates (ISOZK_ISO4=9: the earlier 9 gates, with (4 x^4 : 4 z^4)).
pub fn iso4_coeffs(cc: &mut Circ, x: W, z: W) -> (W, W, W, W, W) {
    let c1 = cc.sub(x, z); let c2 = cc.add(x, z);
    if std::env::var("ISOZK_ISO4").map(|v| v == "9").unwrap_or(false) {
        let z2 = cc.sqr(z); let c0 = cc.scale(c(2), z2);
        let nc24 = cc.sqr(c0); let c0 = cc.scale(c(2), c0); let x2 = cc.sqr(x); let x2 = cc.scale(c(2), x2); let na24 = cc.sqr(x2);
        return (c0, c1, c2, na24, nc24);
    }
    let four = |cc: &mut Circ, a: W| -> W { let v = c(4).mul(&cc.v(a).sqr()); let r = cc.new_w(v); cc.gate([zero(), zero(), one().neg(), c(4), zero()], Some(a), Some(a), Some(r)); r };
    let c0 = four(cc, z); let nc24 = cc.sqr(c0); let x4 = four(cc, x); let na24 = cc.sqr(x4);
    (c0, c1, c2, na24, nc24)
}
pub fn gates_fb(w: &[F], p: &[F], e: &mut Vec<F>) {
    let (x, y, b, idx, l, x2, y2) = (&w[0], &w[1], &w[2], &w[3], &w[4], &w[5], &w[6]);
    let (xq, yq, a) = (&p[0], &p[1], &p[2]);
    e.push(xq.sub(x).mul(idx).sub(&one()));
    e.push(l.sub(&yq.sub(y).mul(idx)));
    let dx = l.sqr().sub(a).sub(xq).sub(&x.add(x));
    e.push(x2.sub(x).sub(&b.mul(&dx)));
    let dy = l.mul(&dx).neg().sub(&y.add(y));
    e.push(y2.sub(y).sub(&b.mul(&dy)));
    e.push(b.sqr().sub(b));
}
pub const NG_FB: usize = 5;

pub struct Rev<'a> { pub cc: &'a mut Circ, pub db: Db, pub x1: X1, pub fb: Fb, one_z: Option<Z> }
type ZP = (Z, Z);
impl<'a> Rev<'a> {
    fn v(&self, w: W) -> F { self.cc.v(w) }
    fn k(&mut self, x: &F) -> W { self.cc.konst(x.clone()) }
    fn kz(&mut self, x: &F) -> Z { Z(self.k(x), self.k(&conj(x))) }
    fn one_z(&mut self) -> Z { if self.one_z.is_none() { let o = self.kz(&one()); self.one_z = Some(o); } self.one_z.unwrap() }
    /// acc + q, q a public point (single wires): lambda from the inverse of x_q - x_acc
    fn add_pub(&mut self, a: &F, acc: (W, W), q: &(F, F)) -> (W, W) {
        let cc = &mut *self.cc;
        let dx = cc.lin1(one().neg(), acc.0, q.0.clone()); let idx = cc.nonzero(dx);
        let dy = cc.lin1(one().neg(), acc.1, q.1.clone()); let l = cc.mul(dy, idx);
        let l2 = cc.sqr(l); let x3 = cc.lin(one(), l2, one().neg(), Some(acc.0), a.add(&q.0).neg());
        let t = cc.sub(acc.0, x3); let u = cc.mul(l, t); let y3 = cc.sub(u, acc.1); (x3, y3)
    }
    fn add_w(&mut self, a: W, p: (W, W), q: (W, W)) -> (W, W) {
        let cc = &mut *self.cc;
        let dx = cc.sub(q.0, p.0); let idx = cc.nonzero(dx); let dy = cc.sub(q.1, p.1); let l = cc.mul(dy, idx);
        let l2 = cc.sqr(l); let s = cc.sub(l2, a); let s = cc.sub(s, p.0); let x3 = cc.sub(s, q.0);
        let t = cc.sub(p.0, x3); let u = cc.mul(l, t); let y3 = cc.sub(u, p.1); (x3, y3)
    }
    /// acc + b q for a public point q and a bit b, in 10 gates: the differences D = S - acc are computed directly.
    fn cond_add_pub(&mut self, a: &F, acc: (W, W), q: &(F, F), b: W) -> (W, W) {
        let cc = &mut *self.cc; let (x, y) = acc; let (xq, yq) = q;
        let m1 = one().neg();
        // (xq - x) idx = 1
        let (vx, vy) = (cc.v(x), cc.v(y)); let dx = xq.sub(&vx);
        let idx = cc.new_w(if is0(&dx) { zero() } else { dx.inv() });
        cc.gate([zero(), xq.clone(), zero(), m1.clone(), m1.clone()], Some(x), Some(idx), None); cc.chk(!is0(&dx), "cond_add_pub: x collision");
        // l = (yq - y) idx
        let l = cc.new_w(yq.sub(&vy).mul(&cc.v(idx))); cc.gate([zero(), yq.clone(), m1.clone(), m1.clone(), zero()], Some(y), Some(idx), Some(l));
        // l2 = l^2 - a - xq ; Dx = l2 - 2x = x3 - x
        let l2 = cc.new_w(cc.v(l).sqr().sub(a).sub(xq)); cc.gate([zero(), zero(), m1.clone(), one(), a.add(xq).neg()], Some(l), Some(l), Some(l2));
        let ddx = cc.lin(one(), l2, c(2).neg(), Some(x), zero());
        // y3 = l (x - x3) - y = -l Dx - y ; Dy = y3 - y = -l Dx - 2y
        let u = cc.new_w(cc.v(l).mul(&cc.v(ddx)).neg()); cc.gate([zero(), zero(), m1.clone(), m1.clone(), zero()], Some(l), Some(ddx), Some(u));
        let ddy = cc.lin(one(), u, c(2).neg(), Some(y), zero());
        let mx = cc.mul(b, ddx); let x2 = cc.add(x, mx); let my = cc.mul(b, ddy); let y2 = cc.add(y, my);
        (x2, y2)
    }
    /// acc + b q as one row of the conditional-addition table
    fn fb_row(&mut self, a: &F, acc: (W, W), q: &(F, F), b: W) -> (W, W) {
        let (x, y, bv) = (self.v(acc.0), self.v(acc.1), self.v(b));
        let dx = q.0.sub(&x); let idx = if is0(&dx) { zero() } else { dx.inv() };
        let l = q.1.sub(&y).mul(&idx);
        let ddx = l.sqr().sub(a).sub(&q.0).sub(&x.add(&x)); let ddy = l.mul(&ddx).neg().sub(&y.add(&y));
        let (x2, y2) = (x.add(&bv.mul(&ddx)), y.add(&bv.mul(&ddy)));
        let (wx, wy) = (self.cc.inp(x2.clone()), self.cc.inp(y2.clone()));
        self.fb.rows.push([x, y, bv, idx, l, x2, y2]); self.fb.pubs.push([q.0.clone(), q.1.clone(), a.clone()]);
        self.fb.wires.push([acc.0, acc.1, b, wx, wy]);
        (wx, wy)
    }
    /// x-only rows: a doubling with (A24 : C24), or a 4-isogeny evaluation with (c0, c1, c2)
    fn x1_row(&mut self, dbl: bool, p: (W, W), k: [W; 3]) -> (W, W) {
        let (x, z) = (self.v(p.0), self.v(p.1)); let kv: Vec<F> = k.iter().map(|&w| self.v(w)).collect();
        let (pz, mz) = (x.add(&z), x.sub(&z)); let zr = zero();
        let row: [F; 12] = if dbl {
            let m1 = pz.sqr(); let m2 = mz.sqr(); let m3 = m2.mul(&kv[1]); let t2 = m1.sub(&m2);
            let ox = m1.mul(&m3); let oz = t2.mul(&kv[0]).add(&m3).mul(&t2);
            [x, z, kv[0].clone(), kv[1].clone(), kv[2].clone(), m1, m2, m3, zr.clone(), zr, ox, oz]
        } else {
            let m1 = pz.mul(&kv[1]); let m2 = mz.mul(&kv[2]); let m3 = pz.mul(&mz).mul(&kv[0]);
            let m4 = m1.add(&m2).sqr(); let m5 = m1.sub(&m2).sqr();
            let ox = m3.add(&m4).mul(&m4); let oz = m5.sub(&m3).mul(&m5);
            [x, z, kv[0].clone(), kv[1].clone(), kv[2].clone(), m1, m2, m3, m4, m5, ox, oz]
        };
        let (wx, wz) = (self.cc.inp(row[10].clone()), self.cc.inp(row[11].clone()));
        self.x1.rows.push(row); self.x1.sig.push(dbl as u64); self.x1.wires.push([p.0, p.1, k[0], k[1], k[2], wx, wz]);
        (wx, wz)
    }
    fn sel(&mut self, b: W, s: (W, W), a: (W, W)) -> (W, W) { (self.cc.select(b, s.0, a.0), self.cc.select(b, s.1, a.1)) }
    /// a doubling row of the doubling table, on wires (x, y) with curve wire a
    fn dbl_row(&mut self, a: W, p: (W, W)) -> (W, W) {
        let (x, y, av) = (self.v(p.0), self.v(p.1), self.v(a));
        let sq = x.sqr(); let ax = av.mul(&x);
        let l = if is0(&y) { zero() } else { c(3).mul(&sq).add(&c(2).mul(&ax)).add(&one()).mul(&y.add(&y).inv()) };
        let x2 = l.sqr().sub(&av).sub(&x.add(&x)); let y2 = l.mul(&x.sub(&x2)).sub(&y);
        let (wx, wy) = (self.cc.inp(x2.clone()), self.cc.inp(y2.clone()));
        self.db.rows.push([x, y, sq, ax, l, x2, y2, av]); self.db.wires.push([p.0, p.1, wx, wy, a]);
        (wx, wy)
    }
    fn dbl_z(&mut self, a: Z, p: ZP) -> ZP {
        let (x0, y0) = self.dbl_row(a.0, ((p.0).0, (p.1).0)); let (x1, y1) = self.dbl_row(a.1, ((p.0).1, (p.1).1));
        (Z(x0, x1), Z(y0, y1))
    }
    fn add_z(&mut self, a: Z, p: ZP, q: ZP) -> ZP {
        let (x0, y0) = self.add_w(a.0, ((p.0).0, (p.1).0), ((q.0).0, (q.1).0)); let (x1, y1) = self.add_w(a.1, ((p.0).1, (p.1).1), ((q.0).1, (q.1).1));
        (Z(x0, x1), Z(y0, y1))
    }
    fn neg_z(&mut self, p: ZP) -> ZP { let y = Z(self.cc.neg((p.1).0), self.cc.neg((p.1).1)); (p.0, y) }
    /// [sum_i b_i 2^i] P + base, by conditional additions of the public multiples (x-coordinates never collide
    /// for the offsets used); on both conjugate sides when `both`.
    fn fixed_base(&mut self, a: &F, base: &(F, F), pt: &(F, F), bits: &[W], both: bool) -> Vec<(W, W)> {
        let sides: Vec<(F, (F, F), (F, F))> = if both { vec![(a.clone(), base.clone(), pt.clone()), (conj(a), (conj(&base.0), conj(&base.1)), (conj(&pt.0), conj(&pt.1)))] }
            else { vec![(a.clone(), base.clone(), pt.clone())] };
        let mut out = vec![];
        for (a, base, pt) in sides {
            let mut acc = (self.k(&base.0), self.k(&base.1)); let mut q = pt.clone();
            for &b in bits {
                acc = self.fb_row(&a, acc, &q, b); q = aff_dbl(&a, &q);
            }
            out.push(acc);
        }
        out
    }
}

pub struct RevOut { pub glue: gl4::GlueOut, pub gates: BTreeMap<&'static str, usize>, pub inv: Vec<W>, pub null_last: Vec<W>, pub ct: F, pub x1: X1, pub fb: Fb,
    /// the chain's schedule and (prover) witness, computed from the gluing's outputs
    pub sc: table4::Sched, pub w4: Option<table4::Wit> }
/// Threshold of the 1-dimensional strategy (ISOZK_REV_T; MIKE uses 16): with the default, the strategy never
/// splits, so that only the chain's kernel is pushed through the gluing.
pub fn dim1_t() -> usize { std::env::var("ISOZK_REV_T").ok().and_then(|v| v.parse().ok()).unwrap_or(1 << 20) }

/// Build the revocation gates. `gnull`, `gout`, `null_last`: the chain's inputs and final null point as the chain's
/// witness has them (projective representatives); the gluing's outputs are scaled to them by witness factors.
pub fn build(cc: &mut Circ, ri: &RevIn, p2: &P2, attr: &F, ct_pub: Option<&F>, db: &mut Db, attr_w: Option<W>) -> RevOut {
    let e = ri.e; let wit = cc.wit; let mut gates = BTreeMap::new(); let mut mark = cc.gates.len();
    let mut rv = Rev { cc, db: Db { rows: vec![], wires: vec![] }, x1: X1 { rows: vec![], sig: vec![], wires: vec![] }, fb: Fb { rows: vec![], pubs: vec![], wires: vec![] }, one_z: None };
    let mut lap = |rv: &mut Rev, name: &'static str| { let n = rv.cc.gates.len(); gates.insert(name, n - mark); mark = n; };
    // ---- the scalar: e bits, x = 3 mod 8 (bits 0, 1, 2 fixed)
    let bits: Vec<W> = (0..e).map(|i| {
        rv.cc.inp(c(if wit { bit(&ri.x, i) } else { 0 }))
    }).collect();
    for (i, v) in [(0, 1u64), (1, 1), (2, 0)] { let k = rv.cc.lin1(one(), bits[i], c(v).neg()); rv.cc.zero(k); }
    lap(&mut rv, "scalar bits");
    // ---- ephemeral key: K = P0 + [x] Q0
    let k = rv.fixed_base(&ri.a0, &ri.p0, &ri.q0, &bits, false)[0];
    lap(&mut rv, "keygen: kernel point");
    // the 4-isogeny chain, as two_isogeny_chain (projective (A24 : C24), balanced strategy)
    {
        let a24v = ri.a0.add(&c(2)).mul(&c(4).inv());
        let mut a24 = rv.cc.konst(a24v); let mut c24 = rv.cc.konst(one());
        let one_w = rv.cc.konst(one()); let zero_w = rv.cc.konst(zero());
        let space = (usize::BITS - e.leading_zeros()) as usize;
        let mut pts: Vec<(W, W)> = vec![(one_w, one_w); space]; let mut orders = vec![0usize; space];
        pts[0] = (k.0, one_w); orders[0] = e + 2; let mut kk = 0;
        for _ in 0..e / 2 {
            while orders[kk] != 2 {
                kk += 1; let m = 2 * (orders[kk - 1] / 4) + (orders[kk - 1] & 1);
                let mut p = pts[kk - 1]; for _ in 0..m { p = rv.x1_row(true, p, [a24, c24, zero_w]); } pts[kk] = p;
                orders[kk] = orders[kk - 1] - m;
            }
            let cc = &mut *rv.cc;
            let (x, z) = pts[kk];
            let (c0, c1, c2, na24, nc24) = iso4_coeffs(cc, x, z);
            for i in 0..kk { pts[i] = rv.x1_row(false, pts[i], [c0, c1, c2]); orders[i] = orders[i].saturating_sub(2); }
            a24 = na24; c24 = nc24; kk = kk.saturating_sub(1);
        }
        let cc = &mut *rv.cc;
        // A_eph is one of the Montgomery coefficients from the final point of order 4 (or their conjugates)
        let (a0, b0) = pts[0];
        let a1 = cc.add(a0, b0); let b1 = cc.sub(a0, b0);
        let i_ = F::i_element(); let a2 = cc.lin(i_.clone(), a1, one(), Some(b1), zero()); let b2 = cc.lin(i_, b1, one(), Some(a1), zero());
        let ae = ri.a_eph.clone();
        let (ae2, aeb2) = (ae.sqr(), conj(&ae).sqr());
        let mut fac = vec![];
        for (a, b) in [(a0, b0), (a1, b1), (a2, b2)] {
            let a4 = cc.sqr(a); let a4 = cc.sqr(a4); let b4 = cc.sqr(b); let b4 = cc.sqr(b4);
            let nn = cc.lin(c(2).neg(), a4, c(2).neg(), Some(b4), zero()); let cc_ = cc.sub(a4, b4);
            let n2 = cc.sqr(nn); let c2_ = cc.sqr(cc_);
            fac.push(cc.lin(ae2.clone(), c2_, one().neg(), Some(n2), zero()));
            fac.push(cc.lin(aeb2.clone(), c2_, one().neg(), Some(n2), zero()));
        }
        let mut pr = fac[0]; for &f in &fac[1..] { pr = cc.mul(pr, f); }
        cc.zero(pr);
    }
    lap(&mut rv, "keygen: chain, A_eph");
    // ---- shared secret, 1-dimensional part on E_M (both conjugate sides)
    let am = ri.am.clone(); let order2_p = { let mut q = ri.pm.clone(); for _ in 0..e + 1 { q = aff_dbl(&am, &q); } q };
    let order2_q = { let mut q = ri.qm.clone(); for _ in 0..e + 1 { q = aff_dbl(&am, &q); } q };
    let nb = &bits[1..e]; // n = (x - 1) / 2
    let sp_c = rv.fixed_base(&am, &order2_p, &ri.pm, nb, true); // [2^(e+1) + n] P on both sides
    let sq_c = rv.fixed_base(&am, &order2_q, &ri.qm, nb, true);
    lap(&mut rv, "shared: scalar multiplications");
    let az = rv.kz(&am);
    let side = |rv: &mut Rev, c2: &(F, F), acc: (W, W), cj: bool| -> (W, W) {
        let a = if cj { conj(&am) } else { am.clone() }; let c2 = if cj { (conj(&c2.0), conj(&c2.1)) } else { c2.clone() };
        rv.add_pub(&a, acc, &c2)
    };
    let sp = { let x = side(&mut rv, &order2_p, sp_c[0], false); let y = side(&mut rv, &order2_p, sp_c[1], true); (Z(x.0, y.0), Z(x.1, y.1)) };
    let sq = { let x = side(&mut rv, &order2_q, sq_c[0], false); let y = side(&mut rv, &order2_q, sq_c[1], true); (Z(x.0, y.0), Z(x.1, y.1)) };
    let pz = (rv.kz(&ri.pm.0), rv.kz(&ri.pm.1)); let qz = (rv.kz(&ri.qm.0), rv.kz(&ri.qm.1));
    let t1 = rv.add_z(az, sq, qz); let t3 = rv.add_z(az, sp, pz);
    let nt3 = rv.neg_z(t3); let nsp = rv.neg_z(sp);
    // the 1-dimensional strategy (advance_strategy with threshold 16)
    let n = e - 2; let space = (usize::BITS - n.leading_zeros() + 1) as usize;
    let mut kp: Vec<[ZP; 2]> = vec![[t1, sq]; 2 * space]; kp[1] = [nt3, nsp];
    let mut orders = vec![0usize; space]; orders[0] = n; let mut kk = 0;
    while orders[kk] != 1 {
        kk += 1; let m = if orders[kk - 1] >= dim1_t() { orders[kk - 1] >> 1 } else { orders[kk - 1] - 1 };
        for t in 0..2 { let mut pr = kp[2 * kk - 2 + t]; for _ in 0..m { pr = [rv.dbl_z(az, pr[0]), rv.dbl_z(az, pr[1])]; } kp[2 * kk + t] = pr; }
        orders[kk] = orders[kk - 1] - m;
    }
    lap(&mut rv, "shared: strategy (PLONK part)");
    // from_gluing_level
    let [t1l, sq32] = kp[2 * kk]; let [nt3l, nsp32] = kp[2 * kk + 1];
    let t4 = rv.add_z(az, t1l, nt3l); let t5 = rv.add_z(az, sq32, nsp32);
    let nsq32 = rv.neg_z(sq32); let q32 = rv.add_z(az, t1l, nsq32);
    let t3l = rv.neg_z(nt3l); let p32 = rv.add_z(az, nsp32, t3l);
    let p16 = rv.dbl_z(az, p32); let q16 = rv.dbl_z(az, q32); let p8 = rv.dbl_z(az, p16); let q8 = rv.dbl_z(az, q16);
    let o = rv.one_z();
    let jac = |p: ZP| -> J { [p.0, p.1, o] };
    let ker: Vec<J> = [p8, q8, q16, p16, t1l, sq32, nt3l, nsp32, t4, t5].into_iter().map(jac).collect();
    let imgs: Vec<[J; 2]> = kp[..2 * kk].iter().map(|pr| [jac(pr[0]), jac(pr[1])]).collect();
    lap(&mut rv, "shared: gluing kernel");
    let glue = gl4::gluing_core(rv.cc, &ri.am, &ri.a24m, &ker, &imgs);
    lap(&mut rv, "shared: gluing");
    // the chain's witness, natively from the gluing's outputs (the circuit's own representatives)
    let sc = table4::schedule_t(e, dim1_t());
    assert_eq!(sc.nglue, glue.out.len(), "the schedule and the gluing disagree on the pushed points");
    let w4 = if wit {
        let p16 = |ws: &[W]| -> table4::P16 { std::array::from_fn(|j| rv.cc.v(ws[j])) };
        let outs: Vec<table4::P16> = glue.out.iter().map(|o| p16(o)).collect();
        Some(table4::witness_native(&sc, &outs, &p16(&glue.null)))
    } else { None };
    let null_last: Vec<F> = match &w4 { Some(w) => (0..16).map(|j| w.sts[table4::S_N + j][sc.steps.len()].clone()).collect(), None => vec![zero(); 16] };
    // ---- invariants of the final null point, KDF, ciphertext
    let cc = &mut *rv.cc;
    let nl: Vec<W> = null_last.iter().map(|v| cc.inp(if wit { v.clone() } else { zero() })).collect();
    let (x0, x3, x5, x6, x9, x15) = (nl[0], nl[3], nl[5], nl[6], nl[9], nl[15]);
    let (t0, t1, t2, t3) = (cc.add(x0, x6), cc.sub(x0, x6), cc.add(x9, x15), cc.sub(x9, x15));
    let (u0, u2, u1, u3) = (cc.add(t0, t2), cc.sub(t0, t2), cc.add(t1, t3), cc.sub(t1, t3));
    let (s0, s1, s2, s3) = (cc.sqr(u0), cc.sqr(u1), cc.sqr(u2), cc.sqr(u3));
    let t = cc.mul(x3, x5); let t = cc.scale(c(16), t);
    let (t0, t1, t2, t3) = (cc.add(s0, s1), cc.sub(s0, s1), cc.add(s2, s3), cc.sub(s2, s3));
    let u2 = cc.sub(t0, t2); let (u1, u3) = (cc.add(t1, t3), cc.sub(t1, t3));
    let (s4, s5, s6, s7, s8, s9) = (cc.add(u1, t), cc.sub(u1, t), cc.add(u2, t), cc.sub(u2, t), cc.add(u3, t), cc.sub(u3, t));
    let i0 = cc.nonzero(s0);
    let mut th: Vec<W> = [s1, s2, s3, s4, s5, s6, s7, s8, s9].iter().map(|&s| cc.mul(s, i0)).collect();
    for i in 0..3 { th[i] = cc.scale(c(2), th[i]); }
    let mut js = [vec![], vec![], vec![], vec![]];
    for &s in &th { let t = cc.sqr(s); let r = cc.mul(s, t); let u = cc.sqr(t); let v = cc.mul(s, u); js[0].push(t); js[1].push(r); js[2].push(u); js[3].push(v); }
    let inv: Vec<W> = js.iter().map(|v| cc.sum(v)).collect();
    if wit { for (w, t) in inv.iter().zip(&ri.inv) { assert!(eq(&cc.v(*w), t), "invariants differ from MIKE's"); } }
    // KDF(k, E_x, L): the invariants, the two F_p parts of A_eph and the label (public), one sponge
    let zf = Fp::decode_reduce(&[0u8; 8]);
    let ae_re = cc.konst(F { re: ri.a_eph.re.clone(), im: zf.clone() }); let ae_im = cc.konst(F { re: ri.a_eph.im.clone(), im: zf });
    let lab = cc.konst(c(LABEL));
    let mut kin = inv.clone(); kin.extend([ae_re, ae_im, lab]);
    let h = sponge(cc, p2, &kin, DOM_KDF);
    let aw = attr_w.unwrap_or_else(|| cc.inp(if wit { attr.clone() } else { zero() })); let ctw = cc.add(aw, h);
    let ct = cc.v(ctw);
    let ctk = cc.konst(ct_pub.cloned().unwrap_or(ct.clone())); cc.equal(ctw, ctk);
    lap(&mut rv, "invariants, KDF, ciphertext");
    *db = std::mem::replace(&mut rv.db, Db { rows: vec![], wires: vec![] });
    let (x1, fb) = (std::mem::replace(&mut rv.x1, X1 { rows: vec![], sig: vec![], wires: vec![] }), std::mem::replace(&mut rv.fb, Fb { rows: vec![], pubs: vec![], wires: vec![] }));
    RevOut { glue, gates, inv, null_last: nl, ct, x1, fb, sc, w4 }
}

/// All tables of the revocation statement and the permutation.
pub fn tables(sc: &table4::Sched, w: Option<&table4::Wit>, cc: &Circ, db: &Db, ro: &RevOut) -> (Vec<Tab>, Vec<u64>) {
    let (mut tabs, dom_rows) = table4::tables(sc, w);
    let nd = db.rows.len().next_power_of_two();
    let dcols: Vec<Vec<F>> = (0..8).map(|k| (0..nd).map(|i| if i < db.rows.len() { db.rows[i][k].clone() } else { zero() }).collect()).collect();
    tabs.push(Tab { name: "db".into(), n: nd, m: db.rows.len(), cols: dcols, pubcols: vec![(0..nd).map(|i| c((i < db.rows.len()) as u64)).collect()],
        wired: vec![vec![0], vec![1], vec![5], vec![6], vec![7]], pt: vec![false; 5], base: 0, lk: None });
    let (tx1, tfb) = x1_fb_tabs(ro); tabs.push(tx1); tabs.push(tfb);
    let np = cc.gates.len().next_power_of_two();
    let mut pcols = vec![vec![zero(); np]; 3];
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(x) = g.w[k] { pcols[k][i] = cc.vals[x].clone(); } } }
    let mut psel: Vec<Vec<F>> = (0..5).map(|k| { let mut v: Vec<F> = cc.gates.iter().map(|g| g.q[k].clone()).collect(); v.resize(np, zero()); v }).collect();
    psel.push(vec![zero(); np]); psel.push((0..np).map(|i| c((i < cc.gates.len()) as u64)).collect());
    tabs.push(Tab { name: "pl".into(), n: np, m: cc.gates.len(), cols: pcols, pubcols: psel, wired: vec![vec![0], vec![1], vec![2]], pt: vec![false; 3], base: 0, lk: None });
    let mut base = 0; for x in tabs.iter_mut() { x.base = base; base += x.ncell() * x.n; }
    let total = base; let wr = table4::wiring(sc, &dom_rows);
    let mut par: Vec<usize> = (0..total).collect();
    fn find(par: &mut Vec<usize>, mut x: usize) -> usize { while par[x] != x { par[x] = par[par[x]]; x = par[x]; } x }
    let union = |par: &mut Vec<usize>, a: usize, b: usize| { let (ra, rb) = (find(par, a), find(par, b)); par[ra] = rb; };
    let cell = |t: usize, col: usize, row: usize, j: usize| table4::cell(&tabs, t, col, row, j);
    for (a, b) in &wr.pairs { for j in 0..16 { union(&mut par, cell(a.0, a.1, a.2, j), cell(b.0, b.1, b.2, j)); } }
    let mut wcell: HashMap<W, usize> = HashMap::new();
    let mut reg = |par: &mut Vec<usize>, w: W, id: usize| match wcell.get(&w) { Some(&y) => union(par, id, y), None => { wcell.insert(w, id); } };
    for (i, g) in cc.gates.iter().enumerate() { for k in 0..3 { if let Some(x) = g.w[k] { reg(&mut par, x, tabs[5].cid(k, i, 0) as usize); } } }
    for (i, ws) in ro.x1.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, tabs[3].cid(k, i, 0) as usize); } }
    for (i, ws) in ro.fb.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, tabs[4].cid(k, i, 0) as usize); } }
    for (i, ws) in db.wires.iter().enumerate() { for (k, &x) in ws.iter().enumerate() { reg(&mut par, x, tabs[2].cid(k, i, 0) as usize); } }
    let wc = |w: W| -> usize { *wcell.get(&w).unwrap_or_else(|| panic!("wire {w} without a cell; glue null {:?}", ro.glue.null.first())) };
    for (gi, uses) in wr.glue_uses.iter().enumerate() { for u in uses { for j in 0..16 { union(&mut par, wc(ro.glue.out[gi][j]), cell(u.0, u.1, u.2, j)); } } }
    let n0 = wr.null0; for j in 0..16 { union(&mut par, wc(ro.glue.null[j]), cell(n0.0, n0.1, n0.2, j)); }
    // the invariants read six coordinates of the final null point
    let nl = wr.null_last; for j in [0, 3, 5, 6, 9, 15] { union(&mut par, wc(ro.null_last[j]), cell(nl.0, nl.1, nl.2, j)); }
    let mut classes: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for x in 0..total { let r = find(&mut par, x); classes.entry(r).or_default().push(x); }
    let mut perm: Vec<u64> = (0..total as u64).collect();
    for cl in classes.values() { for t in 0..cl.len() { perm[cl[t]] = cl[(t + 1) % cl.len()] as u64; } }
    (tabs, perm)
}

/// The x-only and conditional-addition tables of a revocation statement.
pub fn x1_fb_tabs(ro: &RevOut) -> (Tab, Tab) {
    let mut tabs: Vec<Tab> = vec![];
    let col = |rows: usize, f: &dyn Fn(usize) -> F| -> Vec<F> { let n = rows.next_power_of_two(); (0..n).map(|i| if i < rows { f(i) } else { zero() }).collect() };
    let act = |m: usize| -> Vec<F> { let n = m.next_power_of_two(); (0..n).map(|i| c((i < m) as u64)).collect() };
    let (x1, fb) = (&ro.x1, &ro.fb);
    tabs.push(Tab { name: "x1".into(), n: x1.rows.len().next_power_of_two(), m: x1.rows.len(), cols: (0..12).map(|k| col(x1.rows.len(), &|i| x1.rows[i][k].clone())).collect(),
        pubcols: vec![col(x1.rows.len(), &|i| c(x1.sig[i])), act(x1.rows.len())], wired: vec![vec![0], vec![1], vec![2], vec![3], vec![4], vec![10], vec![11]], pt: vec![false; 7], base: 0, lk: None });
    tabs.push(Tab { name: "fb".into(), n: fb.rows.len().next_power_of_two(), m: fb.rows.len(), cols: (0..7).map(|k| col(fb.rows.len(), &|i| fb.rows[i][k].clone())).collect(),
        pubcols: vec![col(fb.rows.len(), &|i| fb.pubs[i][0].clone()), col(fb.rows.len(), &|i| fb.pubs[i][1].clone()), col(fb.rows.len(), &|i| fb.pubs[i][2].clone()), act(fb.rows.len())],
        wired: vec![vec![0], vec![1], vec![2], vec![5], vec![6]], pt: vec![false; 5], base: 0, lk: None });
    let fb = tabs.pop().unwrap(); let x1 = tabs.pop().unwrap(); (x1, fb)
}

/// MIKE key generation alone, for the non-transferability binding to a MIKE key (ISOZK_NT_MIKE): the scalar's
/// bits (x = 3 mod 8), the kernel point P0 + [x] Q0 by conditional additions, and the 4-isogeny chain in the
/// x-only table, as in `build`. Returns the two tables and the projective coefficient (A24 : C24) of the codomain.
pub struct KgOut { pub x1: X1, pub fb: Fb, pub a24: W, pub c24: W, pub bits: Vec<W> }
pub fn keygen_curve(cc: &mut Circ, ri: &RevIn) -> KgOut {
    let e = ri.e; let wit = cc.wit;
    let mut rv = Rev { cc, db: Db { rows: vec![], wires: vec![] }, x1: X1 { rows: vec![], sig: vec![], wires: vec![] }, fb: Fb { rows: vec![], pubs: vec![], wires: vec![] }, one_z: None };
    let bits: Vec<W> = (0..e).map(|i| rv.cc.inp(c(if wit { bit(&ri.x, i) } else { 0 }))).collect();
    for (i, v) in [(0, 1u64), (1, 1), (2, 0)] { let k = rv.cc.lin1(one(), bits[i], c(v).neg()); rv.cc.zero(k); }
    let k = rv.fixed_base(&ri.a0, &ri.p0, &ri.q0, &bits, false)[0];
    let a24v = ri.a0.add(&c(2)).mul(&c(4).inv());
    let mut a24 = rv.cc.konst(a24v); let mut c24 = rv.cc.konst(one());
    let one_w = rv.cc.konst(one());
    let space = (usize::BITS - e.leading_zeros()) as usize;
    let mut pts: Vec<(W, W)> = vec![(one_w, one_w); space]; let mut orders = vec![0usize; space];
    pts[0] = (k.0, one_w); orders[0] = e + 2; let mut kk = 0;
    for _ in 0..e / 2 {
        while orders[kk] != 2 {
            kk += 1; let m = 2 * (orders[kk - 1] / 4) + (orders[kk - 1] & 1);
            let mut p = pts[kk - 1]; let zero_w = rv.cc.konst(zero()); for _ in 0..m { p = rv.x1_row(true, p, [a24, c24, zero_w]); } pts[kk] = p;
            orders[kk] = orders[kk - 1] - m;
        }
        let cc = &mut *rv.cc;
        let (x, z) = pts[kk];
        let (c0, c1, c2, na24, nc24) = iso4_coeffs(cc, x, z);
        for i in 0..kk { pts[i] = rv.x1_row(false, pts[i], [c0, c1, c2]); orders[i] = orders[i].saturating_sub(2); }
        a24 = na24; c24 = nc24; kk = kk.saturating_sub(1);
    }
    KgOut { x1: rv.x1, fb: rv.fb, a24, c24, bits }
}
pub fn kg_tabs(x1: &X1, fb: &Fb) -> (Tab, Tab) {
    let mut ro_like = (X1 { rows: x1.rows.clone(), sig: x1.sig.clone(), wires: x1.wires.clone() }, Fb { rows: fb.rows.clone(), pubs: fb.pubs.clone(), wires: fb.wires.clone() });
    let col = |rows: usize, f: &dyn Fn(usize) -> F| -> Vec<F> { let n = rows.next_power_of_two(); (0..n).map(|i| if i < rows { f(i) } else { zero() }).collect() };
    let act = |m: usize| -> Vec<F> { let n = m.next_power_of_two(); (0..n).map(|i| c((i < m) as u64)).collect() };
    let (x1, fb) = (&mut ro_like.0, &mut ro_like.1);
    let tx = Tab { name: "x1".into(), n: x1.rows.len().next_power_of_two(), m: x1.rows.len(), cols: (0..12).map(|k| col(x1.rows.len(), &|i| x1.rows[i][k].clone())).collect(),
        pubcols: vec![col(x1.rows.len(), &|i| c(x1.sig[i])), act(x1.rows.len())], wired: vec![vec![0], vec![1], vec![2], vec![3], vec![4], vec![10], vec![11]], pt: vec![false; 7], base: 0, lk: None };
    let tf = Tab { name: "fb".into(), n: fb.rows.len().next_power_of_two(), m: fb.rows.len(), cols: (0..7).map(|k| col(fb.rows.len(), &|i| fb.rows[i][k].clone())).collect(),
        pubcols: vec![col(fb.rows.len(), &|i| fb.pubs[i][0].clone()), col(fb.rows.len(), &|i| fb.pubs[i][1].clone()), col(fb.rows.len(), &|i| fb.pubs[i][2].clone()), act(fb.rows.len())],
        wired: vec![vec![0], vec![1], vec![2], vec![5], vec![6]], pt: vec![false; 5], base: 0, lk: None };
    (tx, tf)
}

/// Rows of the challenge isogeny's x-only table: X Z K1 K2 K3 M1..M6 OX OZ, selector (1: two doublings with
/// (A24 : C24) = (K1 : K2); 0: a 4-isogeny evaluation with (K1, K2, K3)); wired: X Z K1 K2 K3 OX OZ.
///   two doublings: M1 = (X+Z)^2, M2 = (X-Z)^2, (M3 : M4) = [2](X : Z), M5 = (M3+M4)^2, M6 = (M3-M4)^2,
///     (OX : OZ) = [2](M3 : M4), where [2] from the squares (a, b) is (a b K2 : ((a-b) K1 + b K2)(a-b));
///   evaluation: as in the table of the key generation (M6 = 0).
pub struct Xq { pub rows: Vec<[F; 13]>, pub sig: Vec<u64>, pub wires: Vec<[W; 7]> }
fn dbl_sq(a: &F, b: &F, k1: &F, k2: &F) -> (F, F) { let t = a.sub(b); (a.mul(b).mul(k2), t.mul(k1).add(&b.mul(k2)).mul(&t)) }
pub fn xq_row(dbl: bool, x: &F, z: &F, k: &[F]) -> [F; 13] {
    let (pz, mz) = (x.add(z), x.sub(z)); let zr = zero();
    if dbl {
        let m1 = pz.sqr(); let m2 = mz.sqr(); let (m3, m4) = dbl_sq(&m1, &m2, &k[0], &k[1]);
        let m5 = m3.add(&m4).sqr(); let m6 = m3.sub(&m4).sqr(); let (ox, oz) = dbl_sq(&m5, &m6, &k[0], &k[1]);
        [x.clone(), z.clone(), k[0].clone(), k[1].clone(), k[2].clone(), m1, m2, m3, m4, m5, m6, ox, oz]
    } else {
        let m1 = pz.mul(&k[1]); let m2 = mz.mul(&k[2]); let m3 = pz.mul(&mz).mul(&k[0]);
        let m4 = m1.add(&m2).sqr(); let m5 = m1.sub(&m2).sqr();
        let ox = m3.add(&m4).mul(&m4); let oz = m5.sub(&m3).mul(&m5);
        [x.clone(), z.clone(), k[0].clone(), k[1].clone(), k[2].clone(), m1, m2, m3, m4, m5, zr, ox, oz]
    }
}
pub const NG_XQ: usize = 8;
pub fn gates_xq(w: &[F], p: &[F], e: &mut Vec<F>) {
    let (x, z, k1, k2, k3) = (&w[0], &w[1], &w[2], &w[3], &w[4]); let m = &w[5..11]; let (ox, oz) = (&w[11], &w[12]);
    let s = &p[0]; let ns = one().sub(s); let (pz, mz) = (x.add(z), x.sub(z));
    let (d3, d4) = dbl_sq(&m[0], &m[1], k1, k2); let (dx, dz) = dbl_sq(&m[4], &m[5], k1, k2);
    let both = |a: F, b: F| s.mul(&a).add(&ns.mul(&b));
    e.push(m[0].sub(&both(pz.sqr(), pz.mul(k2))));
    e.push(m[1].sub(&both(mz.sqr(), mz.mul(k3))));
    e.push(m[2].sub(&both(d3, pz.mul(&mz).mul(k1))));
    e.push(m[3].sub(&both(d4, m[0].add(&m[1]).sqr())));
    e.push(m[4].sub(&both(m[2].add(&m[3]).sqr(), m[0].sub(&m[1]).sqr())));
    e.push(m[5].sub(&s.mul(&m[2].sub(&m[3]).sqr())));
    e.push(ox.sub(&both(dx, m[2].add(&m[3]).mul(&m[3]))));
    e.push(oz.sub(&both(dz, m[4].sub(&m[2]).mul(&m[4]))));
}
/// The challenge isogeny of SQIsign in tables: K = P + [c] Q by one conditional addition of the public point 2^i Q
/// per bit (the table of the MIKE key generation), [4] K, and the chain of lam / 2 4-isogenies with the strategy
/// that minimizes the number of rows (a 4-step down is one row of two doublings; an evaluation is one row).
/// Formulas as in `keygen_curve`, with (A24 : C24) = (x^4 : z^4): the signature scheme's own formulas
/// (circuit::chain4) negate x and the coefficient at every step, and both sets of formulas are unchanged when their
/// inputs are negated, so that after any positive number of steps the two computations differ by the isomorphism
/// x -> -x exactly. Returns the tables, the wire of x(K), the first kernel point of order 4 (for the check that it
/// does not lie above (0, 0)), and the projective coefficient of the codomain in these conventions.
pub struct ChlOut { pub xq: Xq, pub fb: Fb, pub kx: W, pub first: (W, W), pub a24: W, pub c24: W }
pub fn chl_split(n: usize) -> Vec<usize> {
    let mut s = vec![0usize; n + 1]; let mut sp = vec![0usize; n + 1];
    for m in 2..=n {
        let mut best = (usize::MAX, 0usize);
        for i in 1..m { let v = (s[i] + s[m - i] + m, i); if v < best { best = v; } }
        s[m] = best.0; sp[m] = best.1;
    }
    sp
}
pub fn sqi_challenge(cc: &mut Circ, a: &F, pp: &(F, F), qp: &(F, F), bits: &[W]) -> ChlOut {
    let mut rv = Rev { cc, db: Db { rows: vec![], wires: vec![] }, x1: X1 { rows: vec![], sig: vec![], wires: vec![] }, fb: Fb { rows: vec![], pubs: vec![], wires: vec![] }, one_z: None };
    // when the number of bits is a power of two, the first conditional addition is in PLONK gates, so that the
    // table keeps a padding row without doubling its height
    let k = if bits.len().is_power_of_two() && std::env::var("ISOZK_CHL_BIT0").map(|v| v != "table").unwrap_or(true) {
        rv.cc.boolean(bits[0]);
        let mut acc = (rv.k(&pp.0), rv.k(&pp.1)); let mut q = qp.clone();
        acc = rv.cond_add_pub(a, acc, &q, bits[0]); q = aff_dbl(a, &q);
        for &b in &bits[1..] { acc = rv.fb_row(a, acc, &q, b); q = aff_dbl(a, &q); }
        acc
    } else { rv.fixed_base(a, pp, qp, bits, false)[0] };
    let fb = std::mem::replace(&mut rv.fb, Fb { rows: vec![], pubs: vec![], wires: vec![] });
    let cc = &mut *rv.cc;
    let mut xq = Xq { rows: vec![], sig: vec![], wires: vec![] };
    let mut row = |cc: &mut Circ, dbl: bool, p: (W, W), k: [W; 3]| -> (W, W) {
        let kv: Vec<F> = k.iter().map(|&w| cc.v(w)).collect();
        let r = xq_row(dbl, &cc.v(p.0), &cc.v(p.1), &kv);
        let (wx, wz) = (cc.inp(r[11].clone()), cc.inp(r[12].clone()));
        xq.rows.push(r); xq.sig.push(dbl as u64); xq.wires.push([p.0, p.1, k[0], k[1], k[2], wx, wz]);
        (wx, wz)
    };
    let mut a24 = cc.konst(a.add(&c(2)).mul(&c(4).inv())); let mut c24 = cc.konst(one());
    let one_w = c24; let zero_w = cc.konst(zero());
    let n = bits.len() / 2; let sp = chl_split(n);
    let k4 = row(cc, true, (k.0, one_w), [a24, c24, zero_w]);
    let mut stack: Vec<((W, W), usize)> = vec![(k4, n)]; let mut first: Option<(W, W)> = None;
    while !stack.is_empty() {
        let (mut p, mut m) = *stack.last().unwrap();
        while m > 1 {
            let i = sp[m]; let mut q = p;
            for _ in 0..m - i { q = row(cc, true, q, [a24, c24, zero_w]); }
            stack.push((q, i)); p = q; m = i;
        }
        stack.pop();
        if first.is_none() { first = Some(p); }
        let (x, z) = p;
        let (c0, c1, c2, na24, nc24) = iso4_coeffs(cc, x, z);
        let old = std::mem::take(&mut stack);
        for (q, mm) in old { let e = row(cc, false, q, [c0, c1, c2]); stack.push((e, mm - 1)); }
        a24 = na24; c24 = nc24;
    }
    ChlOut { xq, fb, kx: k.0, first: first.unwrap(), a24, c24 }
}
/// The two tables of `sqi_challenge`, each with at least one padding row.
pub fn chl_tabs(xq: &Xq, fb: &Fb) -> (Tab, Tab) {
    let m = xq.rows.len(); let n = (m + 1).next_power_of_two();
    let cols: Vec<Vec<F>> = (0..13).map(|k| (0..n).map(|i| if i < m { xq.rows[i][k].clone() } else { zero() }).collect()).collect();
    let pubcols = vec![(0..n).map(|i| c(if i < m { xq.sig[i] } else { 0 })).collect(), (0..n).map(|i| c((i < m) as u64)).collect()];
    let tx = Tab { name: "xq".into(), n, m, cols, pubcols, wired: vec![vec![0], vec![1], vec![2], vec![3], vec![4], vec![11], vec![12]], pt: vec![false; 7], base: 0, lk: None };
    let (_, mut tf) = kg_tabs(&X1 { rows: vec![], sig: vec![], wires: vec![] }, fb);
    if tf.n == tf.m { tf.n *= 2; for col in tf.cols.iter_mut().chain(tf.pubcols.iter_mut()) { col.resize(tf.n, zero()); } }
    (tx, tf)
}
