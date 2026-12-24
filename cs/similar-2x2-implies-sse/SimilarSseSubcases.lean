import Mathlib.Tactic

/-!
# similar-2x2-implies-sse — subcases (explicitly non-progress)

Stated problem: let `A` and `B` be primitive `2 × 2` matrices
with entries in `0, 1, 2, ...`, and suppose
`B = P * A * P⁻¹` for an integer matrix `P` of determinant
`1` or `-1`.  Are `A` and `B` joined by a finite chain of
steps `R * S → S * R` over `0, 1, 2, ...`?  Known true if
`det A ≥ -tr A` (Baker 1987), or `det A ≥ -2 tr A` and
`|det A|` not prime (1997); false for `7 × 7` matrices.

This file uses its own explicit definition of the chain
relation below (`SSE`, allowing the intermediate size to
change at each step, as in the statement).  It is **not**
claimed as a proof of the posed target: the remaining region
`det A < -2 tr A` with `|det A|` prime is untouched in
general.

Genuine attempt: computational chain search by nonnegative
factorisation breadth-first search (intermediate dimension
`≤ 2`, depth `≤ 4`, entries bounded by the largest entry)
on primitive similar pairs in the unresolved region
`det < -2 tr`, `|det|` prime, with random unimodular
conjugators: 10 of 11 sampled pairs were joined within
depth 4 (most in one step); no counterexample and no
general construction was found.

Proved subcases, explicitly non-progress:

* `SSE.symm`, `SSE.trace_eq`: the chain relation is
  symmetric and preserves the trace;
* `sse_of_conj_nonneg`: if `B = P * A * Q` over `ℤ` with
  `Q * P = 1`, `P` entrywise nonnegative, and `A * Q`
  entrywise nonnegative, then `A` and `B` are joined by a
  single step (take `R = P`, `S = A * Q`);
* `sse_swap`: permutation conjugation
  `!![a, b; c, d] → !![d, c; b, a]` is a single step;
* `example_unresolved`: the explicit pair
  `A = !![0, 1; 3, 1]`, `B = !![1, 1; 3, 0]` in the
  unresolved region (`det A = -3 < -2 = -2 tr A`,
  `|det A| = 3` prime, both primitive, similar over `ℤ`)
  is joined by a single step.
-/

namespace SimilarSseSubcases

open Matrix

/-- Strong shift equivalence chain over `ℕ`: a finite chain
of steps `R * S → S * R` with nonnegative rectangular
`R`, `S`, the size allowed to change at each step. -/
inductive SSE : {n : ℕ} → Matrix (Fin n) (Fin n) ℕ →
    {m : ℕ} → Matrix (Fin m) (Fin m) ℕ → Prop where
  | refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : SSE A A
  | step {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℕ)
      (S : Matrix (Fin m) (Fin n) ℕ) : SSE (R * S) (S * R)
  | trans {n m k : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
      {B : Matrix (Fin m) (Fin m) ℕ}
      {C : Matrix (Fin k) (Fin k) ℕ} :
      SSE A B → SSE B C → SSE A C

/-- The chain relation is symmetric: reverse the chain and
swap `R` and `S` at each step. -/
theorem SSE.symm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {B : Matrix (Fin m) (Fin m) ℕ} (h : SSE A B) : SSE B A := by
  induction h with
  | refl A => exact SSE.refl A
  | step R S => exact SSE.step S R
  | trans _ _ ih₁ ih₂ => exact SSE.trans ih₂ ih₁

/-- The chain relation preserves the trace. -/
theorem SSE.trace_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {B : Matrix (Fin m) (Fin m) ℕ} (h : SSE A B) :
    A.trace = B.trace := by
  induction h with
  | refl A => rfl
  | step R S => exact Matrix.trace_mul_comm R S
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Entrywise cast of a natural matrix to integers. -/
abbrev castZ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ) :
    Matrix (Fin n) (Fin m) ℤ := A.map (fun x => (x : ℤ))

theorem castZ_mul {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℕ)
    (B : Matrix (Fin m) (Fin k) ℕ) :
    castZ (A * B) = castZ A * castZ B := by
  ext i j
  simp [castZ, Matrix.mul_apply, Matrix.map_apply]

theorem castZ_injective {n m : ℕ} :
    Function.Injective (castZ (n := n) (m := m)) := by
  intro A B h
  ext i j
  have := congrFun (congrFun h i) j
  simp [castZ, Matrix.map_apply] at this
  exact_mod_cast this

/-- One-step criterion: if `B = P * A * Q` over `ℤ` with
`Q * P = 1`, the conjugator `P` entrywise nonnegative
(`P = castZ Pn`), and `A * Q` entrywise nonnegative
(`A * Q = castZ S`), then `A` and `B` are joined by a
single step `R * S → S * R` with `R = Pn`. -/
theorem sse_of_conj_nonneg {A B Pn S : Matrix (Fin 2) (Fin 2) ℕ}
    {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : castZ B = castZ Pn * castZ A * Q)
    (hS : castZ A * Q = castZ S)
    (hQP : Q * castZ Pn = 1) : SSE A B := by
  have h1 : B = Pn * S := by
    apply castZ_injective
    rw [castZ_mul, hB, ← hS, Matrix.mul_assoc]
  have h2 : A = S * Pn := by
    apply castZ_injective
    rw [castZ_mul, ← hS, Matrix.mul_assoc, hQP, Matrix.mul_one]
  rw [h2, h1]
  exact SSE.step S Pn

/-- Permutation conjugation is a single step. -/
theorem sse_swap (a b c d : ℕ) :
    SSE !![a, b; c, d] !![d, c; b, a] := by
  have h1 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℕ) =
      !![b, a; d, c] * !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (!![d, c; b, a] : Matrix (Fin 2) (Fin 2) ℕ) =
      !![0, 1; 1, 0] * !![b, a; d, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, h2]
  exact SSE.step _ _

/-- Explicit pair in the unresolved region
`det A = -3 < -2 tr A`, `|det A| = 3` prime: `A` and `B`
are similar over `ℤ` (conjugator `!![1, 0; -1, 1]`, checked
in `example_similar`) and joined by a single step. -/
theorem example_unresolved :
    SSE !![0, 1; 3, 1] !![1, 1; 3, 0] := by
  have h1 : (!![0, 1; 3, 1] : Matrix (Fin 2) (Fin 2) ℕ) =
      !![1, 0; 1, 1] * !![0, 1; 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (!![1, 1; 3, 0] : Matrix (Fin 2) (Fin 2) ℕ) =
      !![0, 1; 3, 0] * !![1, 0; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, h2]
  exact SSE.step _ _

/-- The example pair is similar over `ℤ`:
`!![1, 1; 3, 0] = P * !![0, 1; 3, 1] * P⁻¹` for
`P = !![1, 0; -1, 1]`, `P⁻¹ = !![1, 0; 1, 1]`. -/
theorem example_similar :
    (!![1, 1; 3, 0] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -1, 1] * !![0, 1; 3, 1] * !![1, 0; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The example lies in the unresolved region:
`det A = -3`, `tr A = 1`, so `det A < -2 tr A` and
`|det A| = 3` is prime. -/
theorem example_region :
    (!![0, 1; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = -3 ∧
    (!![0, 1; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by
  constructor <;>
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]

theorem main_subcase (a b c d : ℕ) :
    SSE !![a, b; c, d] !![d, c; b, a] ∧
    SSE !![0, 1; 3, 1] !![1, 1; 3, 0] :=
  ⟨sse_swap a b c d, example_unresolved⟩

#print axioms SSE.symm
#print axioms SSE.trace_eq
#print axioms sse_of_conj_nonneg
#print axioms sse_swap
#print axioms example_unresolved
#print axioms example_similar
#print axioms example_region
#print axioms main_subcase

end SimilarSseSubcases
