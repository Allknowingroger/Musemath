# group-testing-hu-hwang-wang-cutoff — counting bound, exact small cases

Left to Solve biology, Lean contract. **Explicitly non-progress**:
this does not prove the Hu–Hwang–Wang cutoff conjecture
(`M(d, n) = n - 1` for `n ≤ 3d`) for any new constant `c > 21/8`,
does not settle any listed warm-up case `(d, n) = (2,6), (3,8), (3,9),
(4,11), (4,12)`, and does not refute the conjecture.

Model: an adaptive algorithm is a decision tree (`Tree n`); each
internal node tests a subset of the `n` items and branches on whether
the test contains a defective; leaves output the identified set.
`depth` is the worst-case number of tests; `Correct t d` says the tree
identifies every defective set of size `d`.

Proved in `GroupTestingCounting.lean` (sorry-free, standard axioms
only):

- `counting_bound`: a correct tree of depth `t` satisfies
  `Nat.choose n d ≤ 2 ^ t`.
- `depth_ge_of_counting`: if `2 ^ (n - 2) < Nat.choose n d`, every
  correct tree has depth at least `n - 1` — no adaptive algorithm
  beats individual testing.
- Corollaries `depth_ge_1_3`, `depth_ge_2_4`, `depth_ge_2_5`,
  `depth_ge_3_6`, `depth_ge_3_7`, `depth_ge_4_8`: depth at least
  `n - 1` for `(d, n) = (1,3), (2,4), (2,5), (3,6), (3,7), (4,8)`,
  all with `n ≤ 3d`. Combined with the brief's individual-testing
  upper bound `M(d, n) ≤ n - 1` (not formalised here in general)
  these pairs have `M(d, n) = n - 1`.
- `exact_2_4`: `(d, n) = (2, 4)` is exact in the tree model outright —
  every correct tree has depth `≥ 3`, and an explicit depth-`3` tree
  (individual testing of items `0, 1, 2`) is correct.
- `counting_insufficient_2_6`: counting alone cannot settle the first
  warm-up case, since `Nat.choose 6 2 = 15 ≤ 16 = 2 ^ (6 - 2)`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no sorry/admit/native_decide, `#print axioms` =
[propext, Classical.choice, Quot.sound] (counting-insufficiency:
[propext] only).

Duplicate-disclosed: 10 open PRs (#55, #68, #77, #92, #163, #202,
#277, #370, #517, #555) may already certify this or stronger;
handoff/review bodies not read or used, no upstream code read or
copied, independently written, no Builds-on.
