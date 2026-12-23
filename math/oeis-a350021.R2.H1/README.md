# oeis-a350021.R2.H1 — subcases (explicitly non-progress)

Stated H1: for `0 < n` with `¬ 4 ∣ n`, there exist
`w z s k` with `2 ^ k ≤ s` and
`2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2`.
Bounded audit found no elementary full proof. This
entry proves honestly non-progress subcases:

* the conclusion for every `0 < n ≤ 20000` with
  `¬ 4 ∣ n`, by a 20000-entry certificate table
  `(n, w, z, s, k)` over `n = 1..20000` in forty
  chunks of 500, kernel-checked validity and
  coverage (entries with `4 ∣ n` are dummies,
  excluded by the hypothesis; every genuine
  witness has `w ≤ 11`, `z ≤ 141`, `s ≤ 199`,
  `k ≤ 7`);
* infinite families `n = z ^ 2 + 4` for odd `z`
  and `n = z ^ 2 + 5` for even `z`;
* criteria: `n = z ^ 2 + 4` or `n = z ^ 2 + 5`
  with `¬ 4 ∣ n` gives the conclusion;
* necessary conditions on any witness:
  `w ^ 4 ≤ n`, `z ^ 2 ≤ n`, `s ^ 2 ≤ 2 * n`,
  `(2 ^ k) ^ 2 ≤ 2 * n`, and `1 ≤ k → Even s`.

`n > 20000` outside the families/criteria and the
full H1 are untouched. Definitions are standard.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (1m38s,
checker-output-59.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_four, criterion_five,
family_four, family_five, necessary_of_witness
and H1_subcase, [propext] for table1_check, none
for table1_cov. `maxRecDepth` raised and
`decide +kernel` disclosed in the file; two
unused-variable linter warnings. Compile: first
run proof-script errors only (dispatch variable
shadowing, `even_pow` namespace, a redundant
tactic step), fixed, no statement change.

Crowding unverified (desk metadata carries no
open-PR count); handoffs/reviews not read or
used; nothing submitted upstream (no fork).
