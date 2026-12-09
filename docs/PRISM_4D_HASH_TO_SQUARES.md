# PRISM-4D with the two squares read off the hash (exploration, 2026-12-08)

Status: a prototype at levels I, III and V behind the cargo feature
`prism4d`, with a strict encoding. The full account, with the argument
for strong unforgeability and what it rests on, is the trail note
`prism4d-trail.tex`; this file is the pointer for the code. The question
came out of a discussion D. Ray started with P. L. Barreto; the
experiments and this text were produced with Anthropic's Claude in an
exploratory session with P. L. Barreto and have not been checked
independently.

## The idea

The hash outputs the pair `(a_1, a_2)` (`a_1` odd, `a_2` even, both below
`2^(e/2 - 1)`) and the degree is `q = 2^e - a_1^2 - a_2^2`, accepted when
prime. The verifier is the dimension-4 one (one half-chain, two points) on
`E_vk^2 x E_sig^2` with the squares from the hash: no Cornacchia, no
auxiliary isogeny, no challenge isogeny. `e = lambda + 68` (196, 260, 324),
`r = e/2 + 2`.

## Files

- `crates/verify/src/hd/prism4d.rs`: hash, primality test (lambda rounds,
  bases hashed from `q`), wire format, verification from bytes.
- `crates/verify/src/hd/self_contained.rs` (end): `prism4d_check`, with
  the canonical-model and `j` rules.
- `crates/verify/src/hd/params.rs`: under `prism4d` the three levels take
  the exponents above in place of the compact format's, so the compact
  format's own tests do not apply under the feature.
- `crates/sqisign-rs/src/prism4d.rs`: the signer.
- `crates/sqisign-rs/tests/prism4d.rs`, `crates/sqisign-rs/examples/prism4d_bench.rs`.
- `scripts/experiments/prism4d_density.py`, `prism4d_multiplicity.py`.

    cargo test --release -p sqisign-rs --features prism4d --test prism4d
    cargo run --release -p sqisign-rs --features prism4d --example prism4d_bench -- 100 135

## Measured (one session, a shared 2-vCPU Xeon at 2.3 GHz; medians of 100, megacycles)

| | level I | level III | level V |
|---|---|---|---|
| SQIsign v3, this substrate: sign / verify | 62.8 / 7.6 | 249.6 / 20.2 | 449.2 / 50.2 |
| PRISM-4D: sign / verify | 25.6 / 22.1 | 84.6 / 49.7 | 166.1 / 111.8 |
| of which hash and primality | 2.9 | 7.9 | 15.0 |
| signature bytes | 171 | 253 | 329 |

ECLIPSE was not run here (its repository was not reachable from the session).

## Not done

See Section 6 of the trail note: the soundness hypothesis against the
Dim4SQI paper's text, the assumption, the extrapolated multiplicity, a
same-session comparison with ECLIPSE, and the build-wide parameter switch.
