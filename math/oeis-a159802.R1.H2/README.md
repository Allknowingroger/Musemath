# oeis-a159802.R1.H2 — subcases (explicitly non-progress)

Stated H2: `∀ m : ℕ, 500 < m → ∃ p : ℕ,
Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧
p < (2 * m + 1) ^ 2 - 2 * m`.
User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer.  Eight scout batches searched for a
genuinely tractable full, disproof or
structural target; Erdos396, mo-450685
(3x3 `a_i b_j + 1` squares), a ternary
quadratic form and a digit-sum problem
were analysed with no elementary full
proof found.  This fallback is therefore
honestly labelled non-progress, re-leased
explicitly by identifier.
Explicitly non-progress subcases:

* conclusion for every `500 < m ≤ 1500`,
  by a 1000-entry certificate table
  `(m, p, a, fac)` in four chunks of 250,
  kernel-checked validity and coverage
  (Lucas primality via own powmod, prime
  factors of `p - 1` `≤ 20000`, own
  trial-division soundness proved);
* criteria: `4m^2+1` prime, or
  `(2m+1)^2-2m-1` prime;
* necessary: witness prime odd,
  `p ≤ 4m^2+2m`.

`m > 1500` outside the criteria and the
full H2 are untouched.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (46s,
checker-output-122.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed, one
linter warning. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/necessary_of_witness/
h2_subcase, [propext, Quot.sound]
criterion_low/criterion_high,
[propext] table1_check, none table1_cov.
Machinery adapted from own earlier entry
oeis-a065382.R1.H2.R1.H2 (entry 299),
disclosed.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 310 behind 309.
