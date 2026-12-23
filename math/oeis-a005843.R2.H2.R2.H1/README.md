# oeis-a005843.R2.H2.R2.H1 — subcases (explicitly non-progress)

Stated H1: for `51 < n`, there exists a prime
`p ≤ n` with `2 * n < (2 * n - p).minFac ^ 3`.
Bounded audit: no elementary full proof was
found (it needs a prime `p ≤ n` with `2 * n - p`
having no small prime factor, of
Goldbach/prime-pair strength in general). This
entry proves honestly non-progress subcases:

* the conclusion for every `51 < n ≤ 10000`, by a
  9949-entry certificate table `(n, p)` over
  `n = 52..10000` in twenty chunks of at most
  500, kernel-checked validity and coverage:
  every witness has `p ≤ 173` and `2 * n - p`
  prime, certified by an own trial-division test
  (divisors `2..200`, soundness proved), and
  `Nat.minFac` of a prime is itself;
* criterion: a prime `p ≤ n` with `2 * n - p`
  prime and `(2 * n - p) ^ 3 > 2 * n` gives the
  conclusion;
* necessary conditions on any witness `p`:
  `1 < 2 * n - p`, every prime divisor `q` of
  `2 * n - p` satisfies `2 * n < q ^ 3`, and if
  `p` is odd then `2 * n - p` is odd.

`n > 10000` outside the criterion and the full
H1 are untouched. Definitions are standard
(`Nat.Prime`, `Nat.minFac`). Trial-division
machinery adapted from my own earlier entry
oeis-a078611.R2.H1.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (5m39s,
checker-output-58.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_prime,
necessary_of_witness and H1_subcase, [propext]
for table1_check, none for table1_cov.
`maxRecDepth` raised and `decide +kernel`
disclosed in the file. Compile: an `n ≤ 20000`
design was killed after ~10 minutes as too slow
and the bound reduced to 10000; one
proof-script error in necessary_of_witness
fixed, no statement change.

Crowding unverified (desk metadata carries no
open-PR count); handoffs/reviews not read or
used; nothing submitted upstream (no fork).
