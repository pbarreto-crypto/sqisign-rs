# DIM4SQI: one command to test and measure the dimension-4 scheme

Paper: "Improving the Efficiency of 4-Dimensional SQIsign" (Ray, Barreto;
ePrint 2026/2906). This run is for that paper only: the compact format with
the lighter verifier. It leaves out the uncompressed format, the explicit
entry, PRISM-4D and NACRE, and it changes no existing file.

## What to do

1. Be on `main` of `anchorageoss/sqisign-rs` (389890d or later) with these
   three files added: `paper-dim4/dim4_run.sh`,
   `paper-dim4/bench/dim4_summary.py`, `paper-dim4/DIM4_RUN.md`.
2. On the benchmark machine, with the environment you use for
   `paper_session.sh` (QUIET, QUIET_RULE, QUIET_LOAD, OTHER_CPUS,
   SQISIGN_REF, PASSES, ...), run

       bash paper-dim4/dim4_run.sh 13

   where `13` is the pinned core.
3. Send back the one file named on the last line it prints
   (`paper-dim4/bench/sessions/DIM4SQI-<date>-<commit>.tar.gz`).

It runs unattended. Every line it prints starts with `[DIM4SQI]`.

## What it does

1. Tests: the dimension-4 suites (`light`, `one_half`, `two_point`,
   `half_chains`, `compact_rejections`, `compact_roundtrip`,
   `compact_vectors`) and the known-answer tests.
2. Benchmark: one session of `paper_session.sh`, default features.
3. Summary: one page with the compact rows only, saved as
   `DIM4SQI-SUMMARY.txt`, and the archive.

## How it ends

- `DONE: CLEAN`: tests passed, all rows present, signing and the three
  verification rows in the expected order.
- `DONE: NOT CLEAN`: the summary lists what to look at.
- `STOP: TESTS FAILED`: the benchmark was not run; send back the log it
  names.
- `STOP: this is not the tree this run is for`: wrong commit; nothing ran.

## The three rows this is about

Per level, two kernel points and one half-chain:

- `dim4-<level>-verify-two-onehalf`: the verifier as published;
- `dim4-<level>-verify-two-onehalf-light`: the lighter fixed part, same
  accepted set;
- `dim4-<level>-verify-two-onehalf-light-noprime`: the same without the
  verifier's primality test.

## Options

- `DIM4_BUILDS="A B"`: also a second build with the lab feature
  `divstep-inv` (tests and session again, in `B-divsteps`).
- `DIM4_SKIP_TESTS=1`: benchmark and summary only.
- `DIM4_OUT=<dir>`: where the results go.
