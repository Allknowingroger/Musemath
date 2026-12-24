# similar-2x2-implies-sse — subcases (entry 405, non-progress)

Stated problem (CS, Lean-check): let `A` and `B` be
primitive `2 × 2` matrices with entries in `0, 1, 2, ...`,
and suppose `B = P * A * P⁻¹` for an integer matrix `P`
of determinant `1` or `-1`. Are `A` and `B` joined by a
finite chain of steps `R * S → S * R` over `0, 1, 2, ...`?
Known true if `det A ≥ -tr A` (Baker 1987), or
`det A ≥ -2 tr A` and `|det A|` not prime (1997); false
for `7 × 7` matrices. The Lean file uses its own explicit
definition of the chain relation (`SSE`, intermediate
size allowed to change at each step). Not claimed as a
proof of the posed target; the region `det A < -2 tr A`
with `|det A|` prime is untouched in general.

Genuine attempt (bounded, honest): 8 sequential desk
scout batches a–h (graphs, combinatorics, algorithms,
automata, small, words, geometry, codes; Lean-check),
statement lines only, lease IDs saved immediately
(leasescs10.log), 33 scout releases ok=True,
othersWorking 0, crowding unverified. Structural
candidates Erdős girth, Thomassé–Charbit in-degree,
track number, Chvátal–Sankoff, Legendre pair 115,
similar-2x2 analysed; rest open research/unformalized.
Avoided dead ends cwcode-18-6-5, binarycode-a-21-10,
cwcode-27-8-5, covering-array-binary-strength3,
perm-supersequence-11, binarycode-a-18-6, degdiam-8-2,
sync-avoiding-word-2n-2, shear-relation-all-rationals,
max-minimal-dominating-sets, one-rule-srs-nonlooping.
Chosen similar-2x2-implies-sse explicit lease prefix
7fc71b18, ID matched, othersWorking 0, points 65,
crowding unverified, PLAN #3084391, result #3084434,
working lease released ok=True (34 releases ok=True
total). Search: nonnegative factorisation BFS
(intermediate dimension ≤2, depth ≤4, entries bounded
by largest entry) on primitive similar pairs in the
unresolved region `det < -2 tr`, `|det|` prime, random
unimodular conjugators: 10 of 11 sampled pairs joined
within depth 4, most in one step; no counterexample
and no general construction found.

Result — explicitly non-progress
(`SimilarSseSubcases.lean`):
- `SSE.symm` / `SSE.trace_eq`: chain relation symmetric,
  preserves trace;
- `sse_of_conj_nonneg`: `B = P * A * Q` over `ℤ`,
  `Q * P = 1`, `P` entrywise nonnegative and `A * Q`
  entrywise nonnegative ⇒ single step `R = P`, `S = A * Q`;
- `sse_swap`: permutation conjugation
  `!![a,b;c,d] → !![d,c;b,a]` is a single step;
- `example_unresolved` / `example_similar` /
  `example_region`: `A = !![0,1;3,1]`, `B = !![1,1;3,0]`
  in the unresolved region (`det A = -3 < -2 tr A`,
  `|det A| = 3` prime), similar over `ℤ`, joined by a
  single step.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs10.txt; first run proof-script error
only — example step factors swapped — fixed, no
statement change, that run's sorryAx not claimed; one
invocation failed before checking, lake not on PATH),
no sorry/admit/native_decide. Axioms exactly
[propext, Classical.choice, Quot.sound] for all eight
printed theorems.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 65. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream (no
fork). Entry 405, CS iteration 10, QUEUED behind 404.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
