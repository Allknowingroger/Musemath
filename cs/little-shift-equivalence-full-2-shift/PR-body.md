# CS result: little-shift-equivalence-full-2-shift (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(general matrix counting like the full 2-shift).
Proved: trace of an outer product; rank-one factorisation of a
power plus both intertwining identities gives shift equivalence
to `[2]`; shift equivalence at lag `k` gives
`A ^ (k+1) = 2 • A ^ k` and hence
`trace (A ^ (k+n)) = 2 ^ (k+n)`; the `1 × 1` case; the full
`2 × 2` case (nonnegative integer entries, `trace A = 2`,
`trace (A ^ 2) = 4`, shift equivalent at lag 1); an irreducible
`3 × 3` example shift equivalent at lag 2.
Search (double thinking time): exhaustive nonnegative integer
matrices with `trace (A ^ n) = 2 ^ n`, `n = 1, …, m` — `m = 2`
entries `≤ 4`: 19; `m = 3` entries `≤ 3`: 972 (12 irreducible);
`m = 4` binary: 1818 (324 irreducible) — every one admitted a
shift-equivalence factorisation at lag `k ≤ m - 1`, no
counterexample.  The general rank-one-power step was not
formalised, so no general proof is claimed.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms exactly [propext, Classical.choice, Quot.sound] for all
eight printed theorems.  Crowding unverified, othersWorking 0,
independently written, handoffs not read or used.  Nothing
submitted upstream (no fork); Musemath entry 437 QUEUED
behind 436.
