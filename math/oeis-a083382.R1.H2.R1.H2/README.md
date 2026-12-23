# oeis-a083382.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `60 < n` and `2 ≤ row < n`, there
exists a prime `p` with `row * n < p ≤ (row + 1) * n`.
Bounded audit found no elementary full proof
(prime-gap strength). Chosen under the user's
2026-12-23 easy-problem steer (cheapest tractable,
modest scope). Honestly non-progress subcases:

* the conclusion for every `60 < n ≤ 150` and every
  `2 ≤ row < n`, by a 90-entry certificate table
  `(n, prime list, one per row)` in nine chunks of
  10 entries, kernel-checked validity and coverage;
  primality by own trial division (divisors
  `2..200`, soundness proved);
* endpoint criteria: `(row + 1) * n` prime, or
  `row * n + 1` prime (with `1 < n`), each give
  the conclusion;
* necessary conditions: any witness `p` is odd
  and `p ≤ (row + 1) * n`.

`n > 150` outside the criteria and the full H2 are
untouched. Definitions are standard (`Nat.Prime`).
Trial-division machinery adapted from my own
earlier entry oeis-a078611.R2.H1.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m24s, checker-output-61.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `maxRecDepth` raised and
`decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_endpoint, criterion_succ,
necessary_of_witness and H2_subcase; none for
table1_check and table1_cov.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 249 behind 248.
