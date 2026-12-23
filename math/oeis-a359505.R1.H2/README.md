# oeis-a359505.R1.H2 — subcases (explicitly non-progress)

Stated H2: for every prime `p` with
`65536 < p` and `¬ Squarefree (p + 1)`, there
exists `w` with `1 < w`, `w ≤ p * p`,
`p ∣ w - 1`, `Squarefree w`, and every
`q ∈ w.primeFactors` satisfies `q < p`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23
easy-problem steer (scout cap ~4 strict
reached; first easy candidate in batch d,
taken on its dealt lease). Honestly
non-progress subcases:

* conclusion for every prime
  `65536 < p ≤ 70536` with
  `¬ Squarefree (p + 1)`, by a 5000-entry
  certificate table `(p, tag, d, k, fac)`
  over `p = 65537..70536` in twenty chunks
  of 250, kernel-checked validity and
  coverage; dummy entries certify a proper
  divisor `d` of `p` (tag 0, 4554 entries)
  or `Squarefree (p + 1)` by a
  square-divisor loop certificate (tag 1,
  167 entries), witness entries (tag 2,
  279 entries) give `k ≤ 72` and the prime
  factorisation `fac` of `w = k * p + 1`
  into distinct primes `≤ 997` (own
  trial-division test, soundness proved);
* criterion: any such `k`/`fac` data with
  `k + 1 ≤ p` and fac primes `< p` gives
  the conclusion;
* necessary conditions on any witness `w`:
  `w % p = 1` and no prime factor of `w`
  equals `p`.

Prime `p > 70536` outside the criterion and
the full H2 are untouched. Explicitly
non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (34s,
checker-output-116.txt in loop workspace;
representative first chunk probed first,
12s), no `sorry`/`admit`/`native_decide`
(words in comment only), raised
`maxRecDepth` and `decide +kernel`
disclosed; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
finite_range/criterion_fac/
necessary_of_witness/h2_subcase, none
table1_check/table1_cov. Trial-division
machinery adapted from my own earlier entry
oeis-a067843.R1.H1 (entry 302).

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points 14).
Independent work; handoffs/reviews/proof/PR
bodies not read or used. Nothing submitted
upstream (no fork); queued in Musemath as
entry 304 behind 303.
