#!/bin/bash
# NACRE prototype: the statements added on 6 Dec 2026, at level I. Run from WORKDIR/sqisign-rs after the usual
# setup (setup-zw.sh), once crates/isozk/src/circuit.rs and main.rs are the updated files.
# Writes new-statements.log (everything) and new-statements-summary.txt (one line per statement).
set -e
B=target/release; S=$B/examples/e2e_sign
P1=../poseidon2-params/poseidon2_t4_levelI.json
K1=crates/kat/kat/PQCsignKAT_270_SQIsign_p324_3.rsp
cargo build --release -p isozk; cp $B/isozk $B/isozk-l1
export ISOZK_OPEN=zw ISOZK_PATH=1
LOG=new-statements.log; SUM=new-statements-summary.txt; : > $LOG; : > $SUM
run() { # run <label> <command...>
  local label="$1"; shift
  echo "=== $label" >> $LOG
  "$@" >> $LOG 2>&1
  local out; out=$(awk -v l="=== $label" '$0==l{f=1;next} /^=== /{f=0} f' $LOG)
  local gates size
  gates=$(echo "$out" | grep -o '[0-9]* PLONK gates, all' | head -1 | sed 's/, all//')
  size=$(echo "$out" | grep -o 'Ok("ACCEPT"): [0-9]* kB, prove [0-9.]* s, verify [0-9.]* s' | head -1)
  local rej; rej=$(echo "$out" | grep -c 'Err(' || true)
  printf '%-44s %-18s %s; %s rejections\n' "$label" "$gates" "${size:-NOT ACCEPTED}" "$rej" | tee -a $SUM
}
# signatures: plain possession, 8-attribute credential, blind signature, blind issuance (8 visible + 3 hidden)
$S $K1 0 $P1 e0 > /dev/null
M=$($B/isozk-l1 --cred-msg $P1 8); $S $K1 0 $P1 c8 "hex:$M" > /dev/null
M=$($B/isozk-l1 --bsig-msg $P1);   $S $K1 0 $P1 b0 "hex:$M" > /dev/null
M=$(ISOZK_BLIND=3 $B/isozk-l1 --cred-msg $P1 8); $S $K1 0 $P1 cb "hex:$M" > /dev/null
# references (must give 1175 and 1512 gates, as in the session of 30 Nov)
run "possession (reference)"                 $B/isozk-l1 --build e0.txt $P1 --pk e0.rsp:0 --tied
run "credential, 8 attributes (reference)"   env ISOZK_CRED=8 $B/isozk-l1 --build c8.txt $P1 --pk c8.rsp:0 --tied
# new statements
run "blind signature"                        env ISOZK_BSIG=1 $B/isozk-l1 --build b0.txt $P1 --pk b0.rsp:0 --tied --tests
run "blind signature, 16-bit grinding"       env ISOZK_BSIG=1 ISOZK_ZW_POW=16 $B/isozk-l1 --build b0.txt $P1 --pk b0.rsp:0 --tied
run "one-show, on-line (8 + 3 attributes)"   env ISOZK_BLIND=3 ISOZK_CRED=8 $B/isozk-l1 --build cb.txt $P1 --pk cb.rsp:0 --tied --tests
run "one-show, off-line (8 + 3 attributes)"  env ISOZK_BLIND=3 ISOZK_OFFLINE_C=0x1234567 ISOZK_CRED=8 $B/isozk-l1 --build cb.txt $P1 --pk cb.rsp:0 --tied --tests
run "with respect to a commitment"           env ISOZK_WRT=1 ISOZK_CRED=8 $B/isozk-l1 --build c8.txt $P1 --pk c8.rsp:0 --tied --tests
run "record proof (all-or-nothing)"          $B/isozk-l1 --stmt aon $P1 --tests
run "issuance proof (blind issuance)"        $B/isozk-l1 --stmt iss $P1 --tests
echo; echo "summary in $SUM, full output in $LOG"
