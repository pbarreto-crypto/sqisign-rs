#!/usr/bin/env bash
# DIM4SQI: the whole check of the dimension-4 scheme with the lighter
# verifier, in one command. Paper: "Improving the Efficiency of
# 4-Dimensional SQIsign" (Ray, Barreto; ePrint 2026/2906).
#
#   paper-dim4/dim4_run.sh [core]
#
# 1. the correctness tests of the dimension-4 scheme, for both builds;
# 2. the paper's benchmark session (bench/paper_session.sh), for both;
# 3. a one-page summary and one archive to send back.
#
# By default one build, the crate as it is (A-exponentiation). With
# DIM4_BUILDS="A B" a second one follows, B-divsteps, which differs only in
# the field inversion (the lab feature divstep-inv).
#
# Every line this prints starts with [DIM4SQI]. It uses the compact format
# only: no uncompressed rows, no explicit entry, no PRISM-4D, no NACRE, no
# shortest-isogeny scripts. It changes no existing file. The environment of
# paper_session.sh (QUIET, QUIET_RULE, QUIET_LOAD, OTHER_CPUS, SQISIGN_REF,
# PAPER_NOISE, PASSES) is passed through. DIM4_SKIP_TESTS=1 skips step 1.
set -u
CORE="${1:-11}"
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
BENCH="$HERE/bench"
BUILDS="${DIM4_BUILDS:-A}"
COMMIT="$(git -C "$ROOT" rev-parse --short HEAD 2>/dev/null || echo nogit)"
RUN="${DIM4_OUT:-$BENCH/sessions/DIM4SQI-$(date -u +%Y-%m-%d-%H%M)-$COMMIT}"
mkdir -p "$RUN"
RUN="$(cd "$RUN" && pwd)"
LOG="$RUN/DIM4SQI-run.log"

say() { echo "[DIM4SQI] $*" | tee -a "$LOG"; }
banner() {
  say "========================================================================"
  say "DIM4SQI: Improving the Efficiency of 4-Dimensional SQIsign"
  say "         (Ray, Barreto; ePrint 2026/2906): dimension-4 scheme, lighter verifier"
  say "$*"
  say "========================================================================"
}
# run a command, every line of its output tagged and logged
tagged() { "$@" 2>&1 | sed -u 's/^/[DIM4SQI]   /' | tee -a "$LOG"; return "${PIPESTATUS[0]}"; }
name_of() { if [ "$1" = A ]; then echo "A-exponentiation"; else echo "B-divsteps"; fi; }
feat_of() { if [ "$1" = A ]; then echo ""; else echo "divstep-inv"; fi; }

banner "START  commit $COMMIT  core $CORE  builds: $BUILDS"
{
  echo "commit: $(git -C "$ROOT" rev-parse HEAD 2>/dev/null)"
  echo "uncommitted paths: $(git -C "$ROOT" status --short 2>/dev/null | wc -l)"
  echo "started: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "pinned core: $CORE; builds: $BUILDS"
} > "$RUN/IDENT.txt"
tagged cat "$RUN/IDENT.txt"

# The code this run is for must be there: stop at once on the wrong tree.
missing=""
grep -q "skip_primality" "$ROOT/crates/verify/src/hd/self_contained.rs" 2>/dev/null || missing="$missing, the options light and skip_primality"
[ -f "$ROOT/crates/sqisign-rs/tests/light.rs" ] || missing="$missing, tests/light.rs"
grep -q "light-noprime" "$BENCH/src/paper.rs" 2>/dev/null || missing="$missing, the benchmark rows of the lighter verifier"
grep -q "compact_sign_stats_reference" "$ROOT/crates/sqisign-rs/src/compact.rs" 2>/dev/null || missing="$missing, the signer that reduces the lattice once per commitment"
grep -q "PAPER_FEATURES" "$BENCH/paper_session.sh" 2>/dev/null || missing="$missing, paper_session.sh with PAPER_FEATURES"
case " $BUILDS " in *" B "*) [ -f "$ROOT/crates/verify/src/fp/inv_by.rs" ] || missing="$missing, fp/inv_by.rs";; esac
if [ -n "$missing" ]; then
  say "STOP: this is not the tree this run is for. Missing:${missing#,}."
  say "Nothing was run. This needs main of anchorageoss/sqisign-rs at 389890d or later."
  exit 2
fi
say "code check: lighter verifier, current signer, tests and benchmark rows are present"

# ---- 1. tests
: > "$RUN/TESTS.txt"
tests_ok=1
if [ "${DIM4_SKIP_TESTS:-0}" = 1 ]; then
  say "tests skipped (DIM4_SKIP_TESTS=1)"
  echo "skipped on request" >> "$RUN/TESTS.txt"
else
  for b in $BUILDS; do
    n="$(name_of "$b")"; f="$(feat_of "$b")"
    banner "STEP 1 of 3: TESTS, build $n"
    vf="compact${f:+ sqisign-verify/$f}"
    if ( cd "$ROOT" && tagged cargo test --release -p sqisign-rs --features "$vf" \
           --test light --test one_half --test two_point --test half_chains \
           --test compact_rejections --test compact_roundtrip --test compact_vectors ) \
       && ( cd "$ROOT" && tagged cargo test --release -p sqisign-kat ${f:+--features "sqisign-verify/$f"} --test kat ); then
      say "TESTS PASSED, build $n"
      echo "$n: PASSED (dimension-4 suites and known-answer tests)" >> "$RUN/TESTS.txt"
    else
      say "TESTS FAILED, build $n"
      echo "$n: FAILED" >> "$RUN/TESTS.txt"
      tests_ok=0
    fi
  done
fi
if [ $tests_ok = 0 ]; then
  banner "STOP: TESTS FAILED. The benchmark was not run."
  say "Send back this one file: $LOG"
  exit 1
fi

# ---- 2. benchmark sessions
bench_ok=1
for b in $BUILDS; do
  n="$(name_of "$b")"; f="$(feat_of "$b")"
  banner "STEP 2 of 3: BENCHMARK SESSION, build $n"
  mkdir -p "$RUN/$n"
  {
    echo "DIM4SQI: Improving the Efficiency of 4-Dimensional SQIsign (Ray, Barreto; ePrint 2026/2906)"
    echo "This folder: one session of paper_session.sh, compact format, build $n."
    echo "bench features: '${f}'; field inversion: $([ "$b" = A ] && echo exponentiation || echo 'division steps (lab feature divstep-inv)')"
    echo "commit: $(git -C "$ROOT" rev-parse HEAD 2>/dev/null); pinned core: $CORE"
    echo "The three rows this run is about, per level: dim4-<level>-verify-two-onehalf (as published),"
    echo "  ...-light (lighter fixed part), ...-light-noprime (the same without the primality test)."
  } > "$RUN/$n/DIM4SQI-README.txt"
  PAPER_FEATURES="$f" bash "$BENCH/paper_session.sh" "$RUN/$n" "$CORE" 2>&1 | sed -u "s/^/[DIM4SQI $n] /" | tee -a "$LOG"
  if [ "${PIPESTATUS[0]}" = 0 ]; then
    say "SESSION COMPLETE, build $n"
  else
    say "SESSION DID NOT COMPLETE, build $n (see $RUN/$n/session.log)"
    bench_ok=0
  fi
done

# ---- 3. summary and archive
banner "STEP 3 of 3: SUMMARY"
python3 "$BENCH/dim4_summary.py" "$RUN" | tee -a "$LOG"
clean=${PIPESTATUS[0]}
echo "finished: $(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$RUN/IDENT.txt"
ARCHIVE="$(dirname "$RUN")/$(basename "$RUN").tar.gz"
tar -czf "$ARCHIVE" -C "$(dirname "$RUN")" "$(basename "$RUN")"
if [ "$clean" = 0 ] && [ $bench_ok = 1 ]; then
  banner "DONE: CLEAN"
else
  banner "DONE: NOT CLEAN (see the summary above)"
fi
say "Send back this one file: $ARCHIVE"
[ "$clean" = 0 ] && [ $bench_ok = 1 ]
