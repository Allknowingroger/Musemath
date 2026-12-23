# oeis-a245852.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `k > 27` with `k % 500`
in the stated residue list, `0` is a decimal
digit of `8 ^ k`, i.e.
`0 ∈ Nat.digits 10 (8 ^ k)`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer (first easy candidate in scout batch b,
taken on its dealt lease).
Honestly non-progress subcases:

* conclusion for every `27 < k ≤ 1000` with
  `k % 500` in the residue list, by a 162-entry
  table of the relevant `k` in two chunks of
  81, kernel-checked digit membership and
  coverage over `k ≤ 1000`;
* digit-position criterion: if `10 ^ j ≤ 8 ^ k`
  and `(8 ^ k / 10 ^ j) % 10 = 0` then `0` is a
  decimal digit of `8 ^ k`;
* necessary conditions: a zero digit occurs at
  some position `j` with `10 ^ j ≤ 8 ^ k` and
  `(8 ^ k / 10 ^ j) % 10 = 0`.

`k > 1000` outside the criterion and full H1
are untouched. Explicitly non-progress.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (27s, checker-output-110.txt
in loop workspace; representative table probed
first), no `sorry`/`admit`/`native_decide`
(words in comment only), raised `maxRecDepth`
and `decide +kernel` disclosed; no warnings.
Axioms [propext, Classical.choice, Quot.sound]
finite_range/criterion_position/necessary_of_mem/
h1_subcase/table1_check/table2_check,
[propext, Quot.sound] table_cov.
Compile: first full run proof-script errors only
(implicit base in `Nat.getD_digits` not inferred),
fixed with explicit `@`, no statement change;
final 27s.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0, points 7). Independent
work; handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork); queued
in Musemath as entry 298 behind 297.
