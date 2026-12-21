SIGNER RULE AGAINST PRODUCT PAIRS (Dim4 paper, completeness remark)
Built on pbarreto-crypto/sqisign-rs main, commit e11e202 ("Verifier improvements").

Replace these three files in the fork (same paths) and commit:
  crates/verify/src/hd/goodness.rs    two new functions and two new tests
  crates/verify/src/hd/mod.rs         exports the two new functions
  crates/sqisign-rs/src/compact.rs    the signer's loop calls the new test
This README need not be committed.

What changes
  The signer of the dimension-4 formats now sets aside a candidate degree
  whose pair (a1, a2) has 2 a1 + a2 = 2^(e/2 + 1), as the paper says.
  About one candidate in 2^88 at level I: no timing and no signature
  changes (the known-answer vectors of level I still pass).

What does not change
  No verifier. No existing function, structure or option: only two new
  public functions, is_product_pair and signer_keeps_degree. The PRISM-4D
  code and the masked commitment (SIGNET) are untouched.

Tests run on this patch (release build), all passing
  sqisign-verify, feature compact: goodness (5 tests, 2 of them new)
  sqisign-rs, features compact, light-primes, masked, reference-loop:
    compact_vectors, compact_roundtrip, compact_rejections, aggressive,
    light, masked_commitment, response_loop
  paper-dim4/bench: cargo check with light-primes

Seen on the way, NOT caused by this patch
  The feature prism4d of sqisign-rs does not compile on e11e202 itself
  (private items: seeded, to_w, CompactSecretKey fields).
