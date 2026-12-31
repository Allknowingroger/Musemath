import Mathlib.Tactic

/-!
# Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.H2
# subcases (explicitly non-progress)

Stated step: with
`v q j = z.1 * z.2`, where `z` is the
`j`-fold iterate of
`(x, y) ↦ (y, (q-2)*y + q - x)` starting
from `(1, 2*q-1)`, for all naturals
`q j J`, if `5 ≤ q`, `2 ≤ j`, `j < J`
and `10^18 < v q j`, then
`v q j ≠ v 4 J`.

Genuine attempt (bounded, honest): desk
batch a (cap 8) dealt eight steps; this
candidate (deal a3, othersWorking 0,
points 7) was kept on its dealt lease,
ID matched character-for-character, the
other seven leases released verified,
avoiding maths iterations 1-229, the
early 83 entries and recorded dead ends.
Outside Lean, `v q j` was computed for
`5 ≤ q ≤ 500`, `2 ≤ j < 40`: of the
17868 pairs with `v q j > 10^18`, none
equals `v 4 J` for `J` near
`(v q j)^(1/4)` (the only possible size,
since `v 4 J` is quartic in `J`), and no
counterexample was found. But in general
`J` can be as large as about
`(v q j)^(1/4)`, far larger than `j`, so
equality is an exponential-versus-quartic
Diophantine assertion; no general
argument was found and none is available
in Mathlib. Full step untouched.

Result: the conclusion for all `q j`
satisfying the hypotheses whenever
additionally `J ≤ 22359`, by size alone:
the `q = 4` iterate has the closed form
`v 4 J = (2*J^2+4*J+1)*(2*J^2+8*J+7)`,
which is at most `10^18` exactly up to
`J = 22359` (sharp:
`v 4 22360 > 10^18`), while
`10^18 < v q j` by hypothesis. Plus the
closed-form criterion and the necessary
condition that any equality with
`10^18 < v q j` forces `J ≥ 22360`.
Explicitly non-progress.
-/

namespace CrystalsComponentsUnique

/-- The sequence from the stated step,
with the same definition. -/
def v (q j : ℕ) : ℕ :=
  let z := (fun z : ℕ × ℕ =>
    (z.2, (q - 2) * z.2 + q - z.1))^[j]
    (1, 2 * q - 1)
  z.1 * z.2

/-- Closed form for the `q = 4` iterate
pair. -/
theorem pair4 (J : ℕ) :
    (fun z : ℕ × ℕ =>
      (z.2, (4 - 2) * z.2 + 4 - z.1))^[J]
      (1, 2 * 4 - 1)
      = (2 * J ^ 2 + 4 * J + 1,
        2 * J ^ 2 + 8 * J + 7) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih,
      Prod.ext_iff]
    constructor
    · show 2 * J ^ 2 + 8 * J + 7
          = 2 * (J + 1) ^ 2 + 4 * (J + 1) + 1
      ring
    · show (4 - 2) * (2 * J ^ 2 + 8 * J + 7)
          + 4 - (2 * J ^ 2 + 4 * J + 1)
          = 2 * (J + 1) ^ 2 + 8 * (J + 1) + 7
      have h : (4 - 2) * (2 * J ^ 2 + 8 * J + 7)
          + 4 = (2 * J ^ 2 + 4 * J + 1)
          + (2 * (J + 1) ^ 2 + 8 * (J + 1) + 7) := by
        ring
      omega

/-- Criterion: closed form for `v 4 J`. -/
theorem criterion (J : ℕ) :
    v 4 J = (2 * J ^ 2 + 4 * J + 1)
      * (2 * J ^ 2 + 8 * J + 7) := by
  unfold v
  rw [pair4]

/-- `v 4 J ≤ 10^18` for `J ≤ 22359`. -/
theorem v4_le (J : ℕ) (hJ : J ≤ 22359) :
    v 4 J ≤ 10 ^ 18 := by
  rw [criterion]
  have h1 : 2 * J ^ 2 + 4 * J + 1
      ≤ 2 * 22359 ^ 2 + 4 * 22359 + 1 := by
    gcongr
  have h2 : 2 * J ^ 2 + 8 * J + 7
      ≤ 2 * 22359 ^ 2 + 8 * 22359 + 7 := by
    gcongr
  calc (2 * J ^ 2 + 4 * J + 1)
        * (2 * J ^ 2 + 8 * J + 7)
      ≤ (2 * 22359 ^ 2 + 4 * 22359 + 1)
        * (2 * 22359 ^ 2 + 8 * 22359 + 7) :=
        Nat.mul_le_mul h1 h2
    _ ≤ 10 ^ 18 := by norm_num

/-- Sharpness: `v 4 22360 > 10^18`. -/
theorem v4_22360_gt : 10 ^ 18 < v 4 22360 := by
  rw [criterion]
  norm_num

/-- Necessary condition: equality
`v q j = v 4 J` with `10^18 < v q j`
forces `J ≥ 22360`. -/
theorem necessary {q j J : ℕ}
    (hbig : 10 ^ 18 < v q j)
    (heq : v q j = v 4 J) :
    22360 ≤ J := by
  by_contra h
  have := v4_le J (by omega)
  omega

/-- The stated step, restricted to
`J ≤ 22359`. Explicitly non-progress. -/
theorem h2_subcase (q j J : ℕ)
    (_hq : 5 ≤ q) (_hj : 2 ≤ j)
    (_hjJ : j < J) (hbig : 10 ^ 18 < v q j)
    (hJ : J ≤ 22359) :
    v q j ≠ v 4 J := by
  have h := v4_le J hJ
  omega

#print axioms pair4
#print axioms criterion
#print axioms v4_le
#print axioms v4_22360_gt
#print axioms necessary
#print axioms h2_subcase

end CrystalsComponentsUnique
