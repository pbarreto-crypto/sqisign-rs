//! The compact wire format and the byte-level verification entry.
//!
//! ```text
//! signature  = A_com | q | a | b | c_or_d | hint_com_P | hint_com_Q
//! public key = A_pk | hint_pk_P | hint_pk_Q
//! ```
//!
//! `A` is the canonical `F_p^2` encoding (`2 FP` bytes), `q` the response
//! degree in `⌈e/8⌉` bytes little-endian (`q < 2^e`), each scalar the
//! canonical representative in `[0, 2^r)` in `⌈r/8⌉` bytes (the bits above
//! `r` must be zero), and the hints one byte each (the library's table
//! indices; values past the table are the `x + i` fallback). The selector
//! between `c` and `d` is `a`'s parity. Sizes at level I: 142 and 84 bytes
//! (`docs/COMPACT_R3.md`).
//!
//! The decoder is strict about lengths, field elements and the scalars'
//! range; the challenge is recomputed, never transmitted.

use crate::fp::{Fp2, FpBackend};

use super::hd_verify::{hd_challenge, hd_challenge_len, HdReject, MAX_CHAL_BYTES};
use super::params::{
    pk_wire_bytes, sig_wire_bytes, HdLevel, MAX_PK_WIRE_BYTES, MAX_SIG_WIRE_BYTES,
};
use super::self_contained::{hd_verify_with, HdSignature, HdVerifyOptions, HdVerifyReport};
use super::params::{DegreeInt, Scalar};

/// A decoded compact signature.
#[derive(Clone, Debug)]
pub struct ParsedSignature<L: HdLevel> {
    pub a_com: Fp2<L>,
    pub a: Scalar,
    pub b: Scalar,
    pub c_or_d: Scalar,
    pub q: L::Degree,
    pub hint_com_p: u32,
    pub hint_com_q: u32,
}

/// A decoded compact public key.
#[derive(Clone, Debug)]
pub struct ParsedPublicKey<L: FpBackend> {
    pub a_pk: Fp2<L>,
    pub hint_pk_p: u32,
    pub hint_pk_q: u32,
}

/// The largest field encoding of a coordinate, in bytes (level V).
const MAX_FP_BYTES: usize = 84;
/// Scratch space for one packed field, in bytes (a coordinate, at most 669
/// bits).
const MAX_FIELD_BYTES: usize = 88;

/// Appends the low `n` bits of the little-endian `src` at bit `pos` of `out`.
fn put_bits(out: &mut [u8], pos: &mut usize, src: &[u8], n: usize) {
    for i in 0..n {
        let bit = (src[i / 8] >> (i % 8)) & 1;
        let at = *pos + i;
        out[at / 8] |= bit << (at % 8);
    }
    *pos += n;
}

/// Reads `n` bits at bit `pos` of `src` into the little-endian `dst`
/// (cleared first).
fn get_bits(src: &[u8], pos: &mut usize, n: usize, dst: &mut [u8]) {
    for b in dst.iter_mut() {
        *b = 0;
    }
    for i in 0..n {
        let at = *pos + i;
        let bit = (src[at / 8] >> (at % 8)) & 1;
        dst[i / 8] |= bit << (i % 8);
    }
    *pos += n;
}

/// Decode a signature (strict). The layout is bit-packed, least significant
/// bit first: `Re(A_com)` and `Im(A_com)` in `P_BITS` bits each, `(q − 3)/4`
/// in `e − 2` bits, `a`, `b` and `c_or_d` in `r` bits each, the two hints in
/// 8 bits each, then zero padding to a whole byte. Rejects any input that is
/// not the canonical encoding of its fields: a coordinate not below `p` or a
/// nonzero padding bit.
pub fn parse_signature<L: HdLevel>(bytes: &[u8]) -> Result<ParsedSignature<L>, HdReject> {
    if bytes.len() != sig_wire_bytes::<L>() {
        return Err(HdReject::MalformedInput);
    }
    let fp = L::FP2_BYTES / 2;
    let mut pos = 0;
    let mut coord = [0u8; 2 * MAX_FP_BYTES];
    let mut field = [0u8; MAX_FIELD_BYTES];
    get_bits(bytes, &mut pos, L::P_BITS, &mut field);
    coord[..fp].copy_from_slice(&field[..fp]);
    get_bits(bytes, &mut pos, L::P_BITS, &mut field);
    coord[fp..2 * fp].copy_from_slice(&field[..fp]);
    let a_com = Fp2::<L>::decode(&coord[..2 * fp]).ok_or(HdReject::MalformedInput)?;
    // q = 4 f + 3, with f in e − 2 bits
    get_bits(bytes, &mut pos, L::E_EMBED as usize - 2, &mut field);
    let mut carry = 3u16;
    for b in field.iter_mut().take(L::Q_BYTES + 1) {
        let v = ((*b as u16) << 2) | carry;
        *b = v as u8;
        carry = v >> 8;
    }
    let q = L::Degree::from_le_bytes(&field[..L::Q_BYTES + 1]);
    let mut sc = [Scalar::ZERO; 3];
    for s in sc.iter_mut() {
        get_bits(bytes, &mut pos, L::R as usize, &mut field);
        *s = Scalar::from_le_bytes(&field[..L::SCALAR_BYTES]);
    }
    get_bits(bytes, &mut pos, 8, &mut field);
    let hint_com_p = field[0] as u32;
    get_bits(bytes, &mut pos, 8, &mut field);
    let hint_com_q = field[0] as u32;
    // canonical padding
    for i in pos..8 * bytes.len() {
        if (bytes[i / 8] >> (i % 8)) & 1 != 0 {
            return Err(HdReject::MalformedInput);
        }
    }
    Ok(ParsedSignature {
        a_com,
        a: sc[0],
        b: sc[1],
        c_or_d: sc[2],
        q,
        hint_com_p,
        hint_com_q,
    })
}

/// Decode a public key (strict).
pub fn parse_public_key<L: HdLevel>(bytes: &[u8]) -> Result<ParsedPublicKey<L>, HdReject> {
    if bytes.len() != pk_wire_bytes::<L>() {
        return Err(HdReject::MalformedInput);
    }
    let a_pk = Fp2::<L>::decode(&bytes[..L::FP2_BYTES]).ok_or(HdReject::MalformedInput)?;
    Ok(ParsedPublicKey {
        a_pk,
        hint_pk_p: bytes[L::FP2_BYTES] as u32,
        hint_pk_q: bytes[L::FP2_BYTES + 1] as u32,
    })
}

/// Encode a signature into `out` (at least [`sig_wire_bytes`] long) in the
/// bit-packed layout of [`parse_signature`]; returns the length, `None` if
/// `q` is not below `2^e` or not congruent to 3 modulo 4, or a hint exceeds a
/// byte.
pub fn encode_signature<L: HdLevel>(
    a_com: &Fp2<L>,
    a: Scalar,
    b: Scalar,
    c_or_d: Scalar,
    q: &L::Degree,
    hint_com_p: u32,
    hint_com_q: u32,
    out: &mut [u8],
) -> Option<usize> {
    let n = sig_wire_bytes::<L>();
    if out.len() < n || hint_com_p > 255 || hint_com_q > 255 || q.bits() > L::E_EMBED {
        return None;
    }
    let mut qb = [0u8; MAX_FIELD_BYTES];
    q.write_le_bytes(&mut qb[..L::Q_BYTES]);
    if qb[0] & 3 != 3 {
        return None;
    }
    // f = (q − 3)/4 = q >> 2, since q ≡ 3 (mod 4)
    for i in 0..L::Q_BYTES {
        qb[i] = (qb[i] >> 2) | (qb[i + 1] << 6);
    }
    for o in out[..n].iter_mut() {
        *o = 0;
    }
    let fp = L::FP2_BYTES / 2;
    let enc = a_com.encode();
    let enc: &[u8] = enc.as_ref();
    let mut pos = 0;
    put_bits(out, &mut pos, &enc[..fp], L::P_BITS);
    put_bits(out, &mut pos, &enc[fp..2 * fp], L::P_BITS);
    put_bits(out, &mut pos, &qb, L::E_EMBED as usize - 2);
    let mut sb = [0u8; 24];
    for s in [a, b, c_or_d] {
        (s & Scalar::mask(L::R)).write_le_bytes(&mut sb);
        put_bits(out, &mut pos, &sb, L::R as usize);
    }
    put_bits(out, &mut pos, &[hint_com_p as u8], 8);
    put_bits(out, &mut pos, &[hint_com_q as u8], 8);
    debug_assert_eq!(pos, super::params::sig_wire_bits::<L>());
    Some(n)
}

/// Encode a public key into `out` (at least [`pk_wire_bytes`] long).
pub fn encode_public_key<L: HdLevel>(
    a_pk: &Fp2<L>,
    hint_pk_p: u32,
    hint_pk_q: u32,
    out: &mut [u8],
) -> Option<usize> {
    let n = pk_wire_bytes::<L>();
    if out.len() < n || hint_pk_p > 255 || hint_pk_q > 255 {
        return None;
    }
    out[..L::FP2_BYTES].copy_from_slice(a_pk.encode().as_ref());
    out[L::FP2_BYTES] = hint_pk_p as u8;
    out[L::FP2_BYTES + 1] = hint_pk_q as u8;
    Some(n)
}

/// The challenge of a parsed signature under a parsed key, as limbs.
pub fn challenge_limbs<L: HdLevel>(
    sig: &ParsedSignature<L>,
    pk: &ParsedPublicKey<L>,
    message: &[u8],
) -> Option<[u64; 4]> {
    let mut pkb = [0u8; MAX_PK_WIRE_BYTES];
    let n = encode_public_key::<L>(&pk.a_pk, pk.hint_pk_p, pk.hint_pk_q, &mut pkb)?;
    let len = hd_challenge_len::<L>();
    let mut chal = [0u8; MAX_CHAL_BYTES];
    hd_challenge::<L>(&pkb[..n], &sig.a_com, message, &mut chal[..len]);
    let mut limbs = [0u64; 4];
    for (i, limb) in limbs.iter_mut().enumerate() {
        *limb = u64::from_le_bytes(chal[i * 8..i * 8 + 8].try_into().unwrap());
    }
    Some(limbs)
}

/// Verify a parsed signature with the default options (the four-point
/// verifier).
pub fn hd_verify_parsed<L: HdLevel>(
    sig: &ParsedSignature<L>,
    pk: &ParsedPublicKey<L>,
    message: &[u8],
) -> Result<(), HdReject> {
    hd_verify_parsed_with::<L>(sig, pk, message, &HdVerifyOptions::default()).0
}

/// Verify a parsed signature with options: the verdict and the run's report
/// (see [`hd_verify_with`]).
pub fn hd_verify_parsed_with<L: HdLevel>(
    sig: &ParsedSignature<L>,
    pk: &ParsedPublicKey<L>,
    message: &[u8],
    opts: &HdVerifyOptions,
) -> (Result<(), HdReject>, HdVerifyReport) {
    let chal = match challenge_limbs::<L>(sig, pk, message) {
        Some(c) => c,
        None => return (Err(HdReject::BadCurve), HdVerifyReport::default()),
    };
    let hdsig = HdSignature {
        a_pk: pk.a_pk.clone(),
        a_com: sig.a_com.clone(),
        hint_pk_p: pk.hint_pk_p,
        hint_pk_q: pk.hint_pk_q,
        hint_com_p: sig.hint_com_p,
        hint_com_q: sig.hint_com_q,
        chal_limbs: &chal,
        resp_a: sig.a,
        resp_b: sig.b,
        resp_c_or_d: sig.c_or_d,
        q: sig.q,
    };
    hd_verify_with::<L>(&hdsig, opts)
}

/// Verify from bytes with the default options (the four-point verifier).
pub fn hd_verify_bytes<L: HdLevel>(
    signature: &[u8],
    public_key: &[u8],
    message: &[u8],
) -> Result<(), HdReject> {
    hd_verify_bytes_with::<L>(signature, public_key, message, &HdVerifyOptions::default()).0
}

/// Verify from bytes with options: the verdict and the run's report (see
/// [`hd_verify_with`]). A malformed input is rejected before any half-chain,
/// with an empty report.
pub fn hd_verify_bytes_with<L: HdLevel>(
    signature: &[u8],
    public_key: &[u8],
    message: &[u8],
    opts: &HdVerifyOptions,
) -> (Result<(), HdReject>, HdVerifyReport) {
    let sig = match parse_signature::<L>(signature) {
        Ok(s) => s,
        Err(e) => return (Err(e), HdVerifyReport::default()),
    };
    let pk = match parse_public_key::<L>(public_key) {
        Ok(p) => p,
        Err(e) => return (Err(e), HdVerifyReport::default()),
    };
    hd_verify_parsed_with(&sig, &pk, message, opts)
}

/// The wire size of a signature at this level.
pub const fn signature_bytes<L: HdLevel>() -> usize {
    sig_wire_bytes::<L>()
}

/// The wire size of a public key at this level.
pub const fn public_key_bytes<L: HdLevel>() -> usize {
    pk_wire_bytes::<L>()
}

const _: () = assert!(MAX_SIG_WIRE_BYTES >= sig_wire_bytes::<crate::params::P324_3>());
const _: () = assert!(MAX_SIG_WIRE_BYTES >= sig_wire_bytes::<crate::params::P500_27>());
const _: () = assert!(MAX_SIG_WIRE_BYTES >= sig_wire_bytes::<crate::params::P664_17>());
