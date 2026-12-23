# oeis-a074987.R1.H2.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `n : ℕ` with `0 < n`,
`1806 ^ 2 ∣ n`, `¬ 8 ∣ n`,
`∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109,
113, 127, 163, 173, 193, 197, 257] : List ℕ),
p ∣ n → p ^ 2 ∣ n`, `¬ 27 ∣ n` and `13 ∣ n`,
there is `m ≠ n` with `m ≤ 2 * n` and
`Nat.totient m = Nat.totient n`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer. Honestly non-progress subcases:

* swap criterion: if `n = 169 * u` with `0 < u`,
  `¬ 13 ∣ u` and `¬ 157 ∣ u`, then `m = 157 * u`
  works, since `Nat.totient 169 = 156 =
  Nat.totient 157` and both factors are coprime
  to `u`;
* conclusion under the stated hypotheses plus
  the extra conditions `¬ 2197 ∣ n` and
  `¬ 157 ∣ n` (the stated hypotheses give
  `169 ∣ n` from `13 ∣ n` and the list
  condition);
* necessary divisibility conditions
  (`4, 9, 49, 1849, 169 ∣ n`, `¬ 8 ∣ n`,
  `¬ 27 ∣ n`) and positivity of any witness;
* explicit example `n = 1806 ^ 2 * 169`
  satisfying the stated hypotheses and the
  extra conditions, so the subcase is
  non-vacuous.

The full H1 (without the extra conditions) is
untouched. Explicitly non-progress.
Definitions standard (`Nat.totient`).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (8s, checker-output-95.txt
in loop workspace), no
`sorry`/`admit`/`native_decide` (words in comment
only), raised `maxRecDepth` and `decide +kernel`
disclosed for the example; no warnings. Axioms
[propext, Classical.choice, Quot.sound]
totient_169/totient_157/swap_criterion/
h1_subcase/witness_pos, [propext]
necessary_of_hyps/example_nonvacuous.
Compile: first runs timed out in an `omega` step
over divisibility hypotheses; replaced by a
direct case split, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 4). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 283 behind 282.
