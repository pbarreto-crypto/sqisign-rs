# Machine-checked statements for "Improving the Efficiency of 4-Dimensional SQIsign"

Lean 4 (version 4.37.1), core library only: no Mathlib and no other dependency.
Build with `lake build`. Every theorem is proved in full (no `sorry`); the build prints the
axioms used, which are Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is checked

`Kani.lean` -- the matrix identities on coefficient vectors, for all integers a1, a2, q
(hence in every commutative ring):
- F Fhat = Fhat F = (a1^2 + a2^2 + q) I, and F^T Omega = Omega Fhat;
- F and Fhat commute with D; D preserves Omega; D^2 = -1;
- Gamma F Gamma = Fhat; Gamma preserves Omega; Gamma^2 = 1;
- the four kernel lifts g0, ..., g3 are the images under Fhat of e0, e4, e1, e5, and
  D g0 = -g2, D g1 = -g3, D g2 = g0, D g3 = g1.

`Symmetry.lean` -- the lemma on the system for the dual theta null point, over any
commutative ring without zero divisors and any index set:
- the system is invariant under pi when the kernel vectors are paired by pi;
- two solutions are proportional along good edges; a solution that is nonzero at the base
  index has no zero coordinate;
- hence a solution is fixed by pi.

`Sixteen.lean` -- the verifier's sixteen coordinates:
- pi exchanges index bits 0 and 2 and bits 1 and 3, is the table `PI` of the implementation,
  and has the four fixed indices 0, 5, 10, 15;
- the nine edges of the implementation's `TREE_EDGES`, with their images under pi, join all
  sixteen indices;
- squaring and the Hadamard transform commute with pi, and so do the image formula (1) and
  the doubling formula (3) when their constants are fixed by pi;
- `codomain_step`: at a step whose four 8-torsion points are paired by pi and whose kernel
  vectors do not vanish at the ends of the nine edges, a nonzero solution of the system (2)
  is fixed by pi, has no zero coordinate, and is, up to a scalar, the only pi-fixed vector
  satisfying the nine equations. So the two-point step returns the dual null point of the
  four-point step.

## What is not checked

- The geometry: that the automorphism D acts on theta coordinates as pi (Theorems 1 and 2 and
  the proposition on symmetric null points), and that the dual theta null point of the
  codomain satisfies the system (2), which is the correctness of the four-point algorithm.
  The latter is a hypothesis of `codomain_step`.
- The induction over the steps of a half-chain, which composes the statements above, and the
  case where a coordinate read on the orbits vanishes and the two-point step runs the
  four-point computation.
- That these definitions agree with the paper and with the code. The matrices of `Kani.lean`
  are transcribed from the lemmas on the structured kernel block and on the Kani matrices;
  the edges of `Sixteen.lean` from the implementation.
