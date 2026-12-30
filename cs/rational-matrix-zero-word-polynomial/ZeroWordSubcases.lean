import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `rational-matrix-zero-word-polynomial`,
under own explicit definitions.  The posed question -- how many
factors from a finite set of rational `d x d` matrices can be needed
to reach the zero matrix, when some product is zero (catalogue
known: at most `exp (O (sqrt d * log (2d)^2))` factors are enough;
about `d^3 / 216` can be needed, families in dimension `6m` with two
matrices) -- is untouched.  What is proved here is only the
elementary calculus around it: word products concatenate, a zero
factor kills a word, a zero word has a singular factor, scaling a
word, and strictly upper triangular factors die after `d` factors,
with the shift matrix showing `d` is sharp for that family.
-/

namespace ZeroWordSubcases

open Matrix Finset

variable {d : ℕ}

/-- Product of a word of matrices, in list order. -/
def wordProd (l : List (Matrix (Fin d) (Fin d) ℚ)) :
    Matrix (Fin d) (Fin d) ℚ :=
  l.foldr (· * ·) 1

theorem wordProd_nil : wordProd ([] : List (Matrix (Fin d) (Fin d) ℚ)) = 1 :=
  rfl

theorem wordProd_cons (A : Matrix (Fin d) (Fin d) ℚ)
    (l : List (Matrix (Fin d) (Fin d) ℚ)) :
    wordProd (A :: l) = A * wordProd l :=
  rfl

theorem wordProd_append (l₁ l₂ : List (Matrix (Fin d) (Fin d) ℚ)) :
    wordProd (l₁ ++ l₂) = wordProd l₁ * wordProd l₂ := by
  induction l₁ with
  | nil => simp [wordProd]
  | cons A l ih => simp [wordProd_cons, ih, mul_assoc]

theorem wordProd_replicate (A : Matrix (Fin d) (Fin d) ℚ) (n : ℕ) :
    wordProd (List.replicate n A) = A ^ n := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih =>
      rw [List.replicate_succ, wordProd_cons, ih, pow_succ']

/-- A zero factor anywhere in the word kills the whole product. -/
theorem wordProd_eq_zero_of_mem (l : List (Matrix (Fin d) (Fin d) ℚ))
    (h : (0 : Matrix (Fin d) (Fin d) ℚ) ∈ l) : wordProd l = 0 := by
  induction l with
  | nil => simp at h
  | cons A l ih =>
      rw [wordProd_cons]
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · rw [ih h, mul_zero]

/-- Extending a zero word on either side stays zero. -/
theorem wordProd_append_eq_zero_left (l₁ l₂ : List (Matrix (Fin d) (Fin d) ℚ))
    (h : wordProd l₁ = 0) : wordProd (l₁ ++ l₂) = 0 := by
  rw [wordProd_append, h, zero_mul]

theorem wordProd_append_eq_zero_right (l₁ l₂ : List (Matrix (Fin d) (Fin d) ℚ))
    (h : wordProd l₂ = 0) : wordProd (l₁ ++ l₂) = 0 := by
  rw [wordProd_append, h, mul_zero]

/-- Determinant of a word is the product of the determinants. -/
theorem det_wordProd (l : List (Matrix (Fin d) (Fin d) ℚ)) :
    (wordProd l).det = (l.map Matrix.det).prod := by
  induction l with
  | nil => simp [wordProd]
  | cons A l ih => simp [wordProd_cons, det_mul, ih]

/-- A zero word in positive dimension has a singular factor: some
factor must have determinant zero. -/
theorem exists_det_eq_zero_of_wordProd_eq_zero [Nonempty (Fin d)]
    (l : List (Matrix (Fin d) (Fin d) ℚ)) (h : wordProd l = 0) :
    ∃ A ∈ l, A.det = 0 := by
  by_contra hcon
  push Not at hcon
  have hdet : (wordProd l).det ≠ 0 := by
    rw [det_wordProd]
    apply List.prod_ne_zero
    intro hx
    simp only [List.mem_map] at hx
    obtain ⟨A, hA, hdetA⟩ := hx
    exact hcon A hA hdetA
  rw [h] at hdet
  exact hdet (by simp)

/-- In particular a word of invertible factors is never zero. -/
theorem wordProd_ne_zero_of_forall_det_ne_zero [Nonempty (Fin d)]
    (l : List (Matrix (Fin d) (Fin d) ℚ))
    (h : ∀ A ∈ l, A.det ≠ 0) : wordProd l ≠ 0 := by
  intro hz
  obtain ⟨A, hA, hdet⟩ := exists_det_eq_zero_of_wordProd_eq_zero l hz
  exact h A hA hdet

/-- Scaling every factor by `c` scales the word by `c ^ length`. -/
theorem wordProd_map_smul (c : ℚ) (l : List (Matrix (Fin d) (Fin d) ℚ)) :
    wordProd (l.map (c • ·)) = c ^ l.length • wordProd l := by
  induction l with
  | nil => simp [wordProd]
  | cons A l ih =>
      simp only [List.map_cons, wordProd_cons, ih, List.length_cons,
        pow_succ]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Kernel shadow: if `A * B = 0` then `A` kills every vector in the
range of `B`. -/
theorem mulVec_eq_zero_of_mul_eq_zero (A B : Matrix (Fin d) (Fin d) ℚ)
    (h : A * B = 0) (v : Fin d → ℚ) : A.mulVec (B.mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec v A B, h]
  simp

/-- Strictly upper triangular: entries on and below the diagonal
vanish. -/
def StrictUpper (A : Matrix (Fin d) (Fin d) ℚ) : Prop :=
  ∀ i j : Fin d, j.val ≤ i.val → A i j = 0

/-- A product of `n` strictly upper triangular factors vanishes
`n` steps above the diagonal: entry `(i, j)` is zero when
`j < i + n`. -/
theorem wordProd_apply_eq_zero_of_strictUpper
    (l : List (Matrix (Fin d) (Fin d) ℚ))
    (h : ∀ A ∈ l, StrictUpper A) (i j : Fin d)
    (hij : j.val < i.val + l.length) : wordProd l i j = 0 := by
  induction l generalizing i with
  | nil =>
      simp only [wordProd_nil, List.length_nil, add_zero] at hij ⊢
      rw [Matrix.one_apply_ne (by
        intro hEq
        subst hEq
        exact lt_irrefl _ hij)]
  | cons A l ih =>
      rw [wordProd_cons, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val ≤ i.val
      · rw [h A (by simp) i k hk, zero_mul]
      · have hlt : j.val < k.val + l.length := by
          simp only [List.length_cons] at hij
          omega
        rw [ih (fun B hB => h B (List.mem_cons_of_mem A hB)) k hlt,
          mul_zero]

/-- Hence any `d` strictly upper triangular `d x d` factors already
multiply to zero. -/
theorem wordProd_eq_zero_of_strictUpper (l : List (Matrix (Fin d) (Fin d) ℚ))
    (h : ∀ A ∈ l, StrictUpper A) (hlen : d ≤ l.length) :
    wordProd l = 0 := by
  ext i j
  have hij : j.val < i.val + l.length := by
    have hj := j.isLt
    omega
  rw [wordProd_apply_eq_zero_of_strictUpper l h i j hij]
  rfl

/-- The shift matrix: ones on the first superdiagonal. -/
def shift : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => if j.val = i.val + 1 then 1 else 0

theorem strictUpper_shift : StrictUpper (shift : Matrix (Fin d) (Fin d) ℚ) := by
  intro i j hij
  simp only [shift]
  rw [if_neg (by omega)]

/-- `d` shifts multiply to zero. -/
theorem shift_pow_eq_zero : (shift : Matrix (Fin d) (Fin d) ℚ) ^ d = 0 := by
  rw [← wordProd_replicate]
  apply wordProd_eq_zero_of_strictUpper
  · intro A hA
    rw [List.mem_replicate] at hA
    rw [hA.2]
    exact strictUpper_shift
  · simp

/-- But fewer shifts do not: the `(0, k)` entry of `shift ^ k` is
one, for `k < d`.  So `d` is sharp for the shift family. -/
theorem shift_pow_apply_zero (k : ℕ) (hk : k < d) :
    ((shift : Matrix (Fin d) (Fin d) ℚ) ^ k) ⟨0, by omega⟩ ⟨k, hk⟩ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < d := by omega
      rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨k, hk'⟩]
      · have h1 := ih hk'
        have h2 : (shift : Matrix (Fin d) (Fin d) ℚ)
            ⟨k, hk'⟩ ⟨k + 1, hk⟩ = 1 := by
          simp [shift]
        rw [h1, h2, mul_one]
      · intro b _ hb
        by_cases hb1 : b.val = k
        · exfalso
          apply hb
          ext
          exact hb1
        · have : (shift : Matrix (Fin d) (Fin d) ℚ) b ⟨k + 1, hk⟩ = 0 := by
            simp only [shift]
            rw [if_neg (by simp; omega)]
          rw [this, mul_zero]
      · simp

theorem shift_pow_ne_zero (k : ℕ) (hk : k < d) :
    (shift : Matrix (Fin d) (Fin d) ℚ) ^ k ≠ 0 := by
  intro hz
  have h := shift_pow_apply_zero k hk
  rw [hz] at h
  simp at h

/-- Scale arithmetic: dimension is below the exponential scale. -/
theorem scale_window (d : ℕ) : d < 2 ^ d :=
  Nat.lt_two_pow_self

theorem main_subcase :
    (∀ l : List (Matrix (Fin d) (Fin d) ℚ),
      (∀ A ∈ l, StrictUpper A) → d ≤ l.length → wordProd l = 0) ∧
    (shift : Matrix (Fin d) (Fin d) ℚ) ^ d = 0 ∧
    (∀ k < d, (shift : Matrix (Fin d) (Fin d) ℚ) ^ k ≠ 0) :=
  ⟨fun l h hlen => wordProd_eq_zero_of_strictUpper l h hlen,
   shift_pow_eq_zero,
   fun k hk => shift_pow_ne_zero k hk⟩

#print axioms wordProd_append
#print axioms wordProd_replicate
#print axioms wordProd_eq_zero_of_mem
#print axioms det_wordProd
#print axioms exists_det_eq_zero_of_wordProd_eq_zero
#print axioms wordProd_ne_zero_of_forall_det_ne_zero
#print axioms wordProd_map_smul
#print axioms mulVec_eq_zero_of_mul_eq_zero
#print axioms wordProd_apply_eq_zero_of_strictUpper
#print axioms wordProd_eq_zero_of_strictUpper
#print axioms shift_pow_eq_zero
#print axioms shift_pow_apply_zero
#print axioms shift_pow_ne_zero
#print axioms main_subcase

end ZeroWordSubcases
