# DIM4SQI update (10 Dec 2026)

For the paper "Improving the Efficiency of 4-Dimensional SQIsign" (Ray,
Barreto; ePrint 2026/2906). Nothing in this folder is built by cargo here.
The rest of this fork is behind `main` of `anchorageoss/sqisign-rs`, so
please do not test the fork itself: this folder carries eleven files to put
on top of your `main`.

## What to do

    cd <your checkout of anchorageoss/sqisign-rs, main at babd69f or later>
    bash <path to this fork>/dim4-update/apply.sh
    bash paper-dim4/dim4_run.sh 13

with your usual `paper_session.sh` environment (QUIET, OTHER_CPUS,
SQISIGN_REF, PASSES) for the second command, and 13 the pinned core. Then
send back the one `.tar.gz` file named on the last line.

`apply.sh` checks that the eight files it replaces are the ones this update
was made from (`SHA256SUMS-before.txt`) and copies nothing otherwise.

## What the eleven files are

Three new ones, the runner: `paper-dim4/dim4_run.sh`,
`paper-dim4/bench/dim4_summary.py`, `paper-dim4/DIM4_RUN.md` (read this one
for what the run does and how it ends).

Eight edited ones, which add one lab feature, `light-primes`, off by
default:

- `crates/sqisign-rs/src/mp/prime.rs`, `quat/stdorder.rs`, `quat/qlapoty.rs`:
  where a probable-prime test only guards a sum of two squares that is then
  checked (RepresentInteger, Qlapoti), the sieve and the Baillie-PSW part
  only. The witnesses of the extra Miller-Rabin rounds are still drawn, so
  the random stream and every output are unchanged and the known-answer
  tests pass. The prime-norm test of `quat/ideal.rs` is not touched.
- `crates/sqisign-rs/src/compact.rs`, `crates/verify/src/hd/goodness.rs`,
  `crates/verify/src/hd/mod.rs`: the compact signer accepts a degree after
  trial division when the verifier's norm equation succeeds, without the
  forty Miller-Rabin rounds (pairs with the verifier option
  `skip_primality`).
- `crates/sqisign-rs/Cargo.toml`, `paper-dim4/bench/Cargo.toml`: the feature.

## What was seen in a sandbox (2 cores, not the benchmark machine)

Every key and signature is byte for byte the same with and without the
feature. Signing, megacycles, without and with it:

| | I | III | V |
|---|---|---|---|
| dimension 2 | 62.1 / 57.6 | 222.6 / 182.9 | 451.8 / 386.8 |
| dimension 4 (compact) | 29.6 / 28.8 | 94.9 / 89.2 | 179.7 / 172.6 |

The known-answer tests and the dimension-4 suites pass with the feature.
The run builds with it by default (`DIM4_BUILDS=A` for the crate as it is).
