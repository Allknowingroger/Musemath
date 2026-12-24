# little-shift-equivalence-full-2-shift — subcases (entry 437, non-progress)

Stated problem (CS, Lean-check): a matrix that counts like the
full 2-shift — is it the full 2-shift?  The extracted statement
was a placeholder skeleton (withheld), so the Lean file uses its
own explicit definitions (`outer`, `ShiftEquivTwo`): a
nonnegative integer matrix counts like the full 2-shift when
`trace (A ^ n) = 2 ^ n`, and is shift equivalent to `[2]` at lag
`k` when nonnegative integer vectors `R, S` satisfy
`A ^ k = R ⊗ S`, `∑ i, S i * R i = 2 ^ k`, `A *ᵥ R = 2 • R`,
`S ᵥ* A = 2 • S`.  Not claimed as a proof of the posed target
under upstream definitions; the general question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (trees, networks, graphs, automata, codes, geometry,
combinatorics, algorithms; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs42.log); 37 scout releases ok=True (batches a/b
`nothing_matches` twice, batch c stopped after two consecutive
`held_elsewhere`, several other `held_elsewhere` deals with no
lease), othersWorking 0, crowding unverified.  Structural
candidates included discounted-sum automata, little shift
equivalence, sync testing, transitive CA mixing, binary q-Fano
plane, MISR PTAS, flip graph 3D, Gasca–Maeztu 7, Erdős girth,
explicit vertex expanders, streaming reachability, dynamic
matching and hypergraph dualization, all open research, analysed
and released with no claim; dead ends incl. median-comparisons
avoided.  Chosen little-shift-equivalence-full-2-shift by
explicit lease.

Search (side probes, not formalised except the small cases):
exhaustive over nonnegative integer matrices with
`trace (A ^ n) = 2 ^ n` for `n = 1, …, m` (`little42_search.py`):
`m = 2`, entries `≤ 4`: 19 matrices (1 irreducible);
`m = 3`, entries `≤ 3`: 972 matrices (12 irreducible);
`m = 4`, binary entries: 1818 matrices (324 irreducible).
Every one admitted a shift-equivalence factorisation at some
lag `k ≤ m - 1` with nonnegative integer `R, S` and both
intertwining identities; lag distributions `{1: 19}`,
`{1: 144, 2: 828}`, `{1: 54, 2: 732, 3: 1032}`.  No
counterexample was found.  The heuristic reason is that the
trace conditions force characteristic polynomial
`x ^ (m-1) (x - 2)`, so `A ^ (m-1)` has rank one and factors
through a primitive nonnegative integer column; formalising
that rank-one step in general was not achieved here, so no
general proof is claimed.  Disclosure: one local `grep` over
the workspace accidentally printed a fragment of an unrelated
old maths scout JSON (including a placeholder skeleton); it was
not read for content, not used, and is unrelated to this
problem.  No handoffs/reviews/proof bodies for this problem
were read or used, nothing else inadvertently seen.

Proved Lean subcases, explicitly non-progress
(`LittleShiftSubcases.lean`):
* `trace_outer`: trace of an outer product;
* `shiftEquivTwo_of_factorisation`: rank-one factorisation of a
  power plus both intertwining identities gives shift
  equivalence (sufficiency criterion);
* `shiftEquivTwo_pow_succ`: shift equivalence at lag `k` gives
  `A ^ (k+1) = 2 • A ^ k`;
* `trace_pow_add_of_shiftEquivTwo`: hence
  `trace (A ^ (k+n)) = 2 ^ (k+n)` for all `n` (necessity of the
  counting condition at large powers);
* `shiftEquivTwo_one`: the `1 × 1` case;
* `shiftEquivTwo_two`: the full `2 × 2` case — nonnegative
  integer entries with `a + d = 2` and
  `a ^ 2 + d ^ 2 + 2 * b * c = 4` (i.e. `trace A = 2`,
  `trace (A ^ 2) = 4`) are shift equivalent to `[2]` at lag 1,
  by the case split `a = 0, 1, 2` with `b * c = a * d`;
* `example_three`: irreducible `3 × 3` example
  `!![0,0,1; 1,1,0; 1,1,1]`, shift equivalent at lag 2, its
  square being `![1,1,2] ⊗ ![1,1,1]`;
* `main_subcase`: `2 × 2` classification with trace consequence.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs42.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all eight printed
theorems.  Early runs had proof-script errors only (dotProduct
name, calc factor, dvd orientation, simp argument cleanup),
fixed with no statement change; those runs' sorryAx is not
claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  Nothing submitted
upstream (no fork); Musemath entry 437 QUEUED behind 436.
Skip little-shift-equivalence-full-2-shift as a fresh attempt
without a general rank-one-power formalisation method.
