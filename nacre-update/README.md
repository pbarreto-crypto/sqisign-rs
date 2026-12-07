# NACRE prototype update (6 Dec 2026)

This folder is self-contained and is not part of the workspace of this repository: nothing here is built by cargo.
It carries an update for the NACRE prototype tree of the timing session of 30 Nov 2026
(nacre-software.zip sha256 d2f7398b..., nacre-zw.zip sha256 a839f4ac..., set up with setup-zw.sh).

## Install into the prototype tree (WORKDIR is the folder that setup-zw.sh created)

    cp circuit.rs main.rs      WORKDIR/sqisign-rs/crates/isozk/src/
    cp run-new-statements.sh   WORKDIR/sqisign-rs/

Only these two source files change. To check that the tree is at the right baseline first, compare the other
files of WORKDIR/sqisign-rs/crates/isozk/src with `SHA256SUMS-isozk-src.txt` (all lines except circuit.rs and
main.rs should match before the copy; all lines after it):

    cd WORKDIR/sqisign-rs/crates/isozk/src && sha256sum -c /path/to/nacre-update/SHA256SUMS-isozk-src.txt

## Run (level I)

    cd WORKDIR/sqisign-rs && bash run-new-statements.sh

It rebuilds isozk, signs what it needs, runs nine statements, and writes `new-statements-summary.txt` and
`new-statements.log`. Please send both back.

## What to expect
`expected-summary-sandbox.txt` is the summary of a sandbox run. Gate counts and rejection counts must match
exactly, sizes within 1 kB; the times are what the rerun is for. The two reference lines must show 1175 and
1512 gates, as in the session.

## What the update adds (no existing statement changes)
- ISOZK_BSIG=1, --bsig-msg: the blind signature.
- ISOZK_BLIND=j, ISOZK_SERIAL, ISOZK_OFFLINE_C: blind issuance and one-show credentials, on-line and off-line.
- ISOZK_WRT=1: a presentation with respect to a commitment.
- --stmt aon | iss: the record proof of all-or-nothing non-transferability and the issuance proof of blind issuance.
