#!/usr/bin/env bash
# DIM4SQI update: copy the eleven files of dim4-update/files into a checkout
# of main of anchorageoss/sqisign-rs (babd69f or later), after checking that
# the eight files it replaces are the ones it was made from.
#
#   cd <checkout of anchorageoss/sqisign-rs main>
#   bash <path to the fork>/dim4-update/apply.sh
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
say() { echo "[DIM4SQI] $*"; }
[ -f crates/sqisign-rs/src/compact.rs ] && [ -d paper-dim4/bench ] || { say "STOP: run this from the root of a sqisign-rs checkout."; exit 2; }
grep -q "compact_sign_stats_reference" crates/sqisign-rs/src/compact.rs && grep -q "skip_primality" crates/verify/src/hd/self_contained.rs \
  || { say "STOP: this checkout is not main of anchorageoss/sqisign-rs at babd69f or later (it lacks the current signer or the lighter verifier). Nothing was copied."; exit 2; }
bad=0
while read -r sum f; do
  now="$(sha256sum "$f" 2>/dev/null | cut -d' ' -f1)"
  new="$(grep "  $f\$" "$HERE/SHA256SUMS-after.txt" | cut -d' ' -f1)"
  if [ "$now" != "$sum" ] && [ "$now" != "$new" ]; then say "differs from the baseline: $f"; bad=1; fi
done < "$HERE/SHA256SUMS-before.txt"
if [ $bad = 1 ] && [ "${DIM4_FORCE:-0}" != 1 ]; then
  say "STOP: the files above changed on main since this update was made. Nothing was copied."
  say "(DIM4_FORCE=1 copies anyway; then review the diff.)"
  exit 1
fi
cp -r "$HERE/files/." . || { say "STOP: the copy failed."; exit 1; }
( sha256sum -c --quiet "$HERE/SHA256SUMS-after.txt" ) || { say "STOP: the copied files do not match."; exit 1; }
say "eleven files copied (three new, eight replaced). The feature light-primes is off by default."
say "next: bash paper-dim4/dim4_run.sh 13"
