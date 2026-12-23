# oeis-a005563.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every `n k : ℕ` with
`8 ≤ k`, `n ^ 2 ≠ k.factorial + 1`
(Brocard's problem). Bounded audit found
no elementary full proof. Chosen under
the user's 2026-12-23 easy-problem steer
(scout cap ~4 strict reached with no easy
candidate in four batches; this stored
fallback, assessed in iteration 116, was
taken by explicit lease). Honestly
non-progress subcases:

* conclusion for every `8 ≤ k ≤ 500` and
  every `n`, by a 493-entry
  modulus-certificate table `(k, m, r)` in
  two chunks of at most 250,
  kernel-checked validity and coverage:
  `r = (k ! + 1) % m` (via an own
  factorial-mod checker, soundness proved)
  and `r` is not a square residue mod `m`
  (`m ≤ 587` in the table);
* modulus criterion: if `0 < m` and no
  `x < m` has `(x * x) % m = (k ! + 1) % m`
  then `n ^ 2 ≠ k.factorial + 1` for all `n`;
* necessary conditions: a solution with
  `2 ≤ k` has `n` odd and `1 < n`;
* sharpness examples below the stated
  range: `5 ^ 2 = 4 ! + 1`,
  `11 ^ 2 = 5 ! + 1`, `71 ^ 2 = 7 ! + 1`.

`k > 500` outside the criterion and the
full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (38s,
checker-output-119.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words in
comment only), raised `maxRecDepth` and
`decide +kernel` disclosed, no warnings.
Axioms [propext, Quot.sound] for
finite_range and h2_subcase, [propext] for
criterion and examples,
[propext, Classical.choice, Quot.sound]
for necessary_of_eq, none for
table1_check/table1_cov. Compile: first
full run proof-script errors only
(factorial-mod congruence form, coverage
recursion depth, add-mod form, even/odd
lemma names), fixed after standalone
probes, no statement change; final 38s.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 15).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 307 behind 306.
