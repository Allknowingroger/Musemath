# oeis-a232891.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `n > 0` and prime `q ≠ 2`,
`n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (cheapest tractable, modest scope).
Honestly non-progress subcases:

* the conclusion for every `1 ≤ n ≤ 200`, by a
  certified list of the first 200 primes
  (completeness by filtering `range 1224` with
  an own trial-division test, soundness and
  completeness proved; `Nat.nth Nat.Prime k`
  identified with the list entry by induction)
  and a 200-entry floor-root certificate table
  `(n, p, a3, a5, a7, a11, a13, a17)` in two
  chunks of 100, kernel-checked validity and
  coverage: `a_q ^ q < n * p + 1 < (a_q + 1) ^ q`
  for `q ∈ {3,5,7,11,13,17}`, larger odd prime
  `q` excluded since `2 ^ 19 > 200 * 1223 + 1`;
* a between-consecutive-powers criterion;
* necessary conditions on any equality:
  `2 ≤ x` and `2 ^ q ≤ n * nthPrime + 1`.

`n > 200` outside the criterion and the full H2
are untouched. Definitions are standard
(`Nat.Prime`, `Nat.nth`). Trial-division /
nth-prime machinery adapted from my own earlier
entries.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (21s, checker-output-64.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `maxHeartbeats`/`maxRecDepth`
raised and `decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_between, necessary_of_eq,
H2_subcase and nth_prime_eq_get; [propext]
table1_check; none table1_cov; two unused-variable
linter warnings. Compile: first runs proof-script
errors only (missing Nat.nth imports, decidable-
inequality extraction, q=18 exclusion, norm_num
timeout in large context fixed by a standalone
lemma), no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 252 behind 251.
