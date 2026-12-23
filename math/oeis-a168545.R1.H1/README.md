# oeis-a168545.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `M`, there are `k > M`,
`b ≤ 1`, a prime `p` and `0 < e` with
`25 * k ^ 2 + (23 + 4 * b) * k + (5 + 2 * b) = p ^ e`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch a,
taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `M ≤ 5000`, by a
  5001-entry certificate table `(M, k, b, p, a, fac)`
  in twenty-one chunks of at most 250,
  kernel-checked validity and coverage; in each
  entry `e = 1` and `p` is certified prime by a
  Lucas witness `a ≤ 31`, prime factors of
  `p - 1` all `≤ 5000` certified by own
  trial-division test (soundness proved), checked
  by own binary modular exponentiation, soundness
  via Mathlib's `lucas_primality`;
* criteria: `k = M + 1` with `b = 0` or `b = 1`
  when the corresponding value is prime;
* necessary bounds for any witness.

`M > 5000` outside the criteria and full H1 are
untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (2m35s, checker-output-108.txt
in loop workspace; representative worst chunk
probed first, 16s), no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; two linter
warnings. Axioms [propext, Classical.choice,
Quot.sound] finite_range/criterion_zero/
criterion_one/H1_subcase, [propext, Quot.sound]
necessary_of_witness, [propext] table1_check,
none table1_cov.
Compile: first probe runs proof-script errors
only (stray doc-comment from machinery extraction,
obtain-pattern bracket count), fixed, no statement
change; final 2m35s. Powmod/Lucas/trial-division
machinery adapted from own earlier entry
OeisA109908.conjecture.R1.H3, disclosed.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 14). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 296 behind 295.
