# oeis-a219026.R1.H1 — subcases (explicitly non-progress)

Stated H1: for odd `n` with `150 < n`, there
exists a prime `p ≤ n` with `2*n - p` and
`2*n + p - 2` both prime. Bounded audit found no
elementary full proof (prime-pair strength).
Chosen under the user's 2026-12-23 easy-problem
steer (cheapest tractable, modest scope).
Honestly non-progress subcases:

* the conclusion for every odd `150 < n ≤ 5000`,
  by a 4850-entry certificate table `(n, p)` over
  `n = 151..5000` in twenty chunks of at most 250,
  kernel-checked validity and coverage: witnesses
  `p ≤ 827` certify primality of `p`, `2*n - p`
  and `2*n + p - 2` by an own trial-division test
  (divisors `2..130`, soundness proved), dummy
  entries certify `n` even;
* criteria: `2*n - 3, 2*n + 1` prime (`p = 3`), or
  `2*n - 5, 2*n + 3` prime (`p = 5`);
* necessary conditions on any witness `p` for odd
  `n > 150`: `p` odd and `p ≠ 2`.

`n > 5000` outside the criteria and the full H1
are untouched. Definitions are standard
(`Nat.Prime`). Trial-division machinery adapted
from my own earlier entry oeis-a078611.R2.H1.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m31s,
checker-output-66.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range/criterion_three/criterion_five/
necessary_of_witness/H1_subcase, none
table1_check/table1_cov. Compile: first runs
proof-script errors only (And-projection nesting;
trial-division bound raised 120 to 130), fixed,
no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 254 behind 253.
