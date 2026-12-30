import Mathlib.Tactic

/-!
Non-progress subcases for `monotone-influence-vs-sensitivity`,
under own explicit definitions.  The posed Servedio-Tan question
-- whether total influence of a monotone Boolean function is at
most a fixed power `sens(f)^delta` of its sensitivity
(catalogue known: upper bound `ln 2 * s(f) * (1+o(1))`,
constructions with influence `Omega(s^0.61)`) -- is untouched.
No power bound, no construction and no lower bound is proved.
What is proved is only the elementary calculus: sensitivity and
influence counts, the average-sensitivity identity, influence at
most any uniform sensitivity bound (the trivial linear bound),
monotone sensitive-coordinate sign, dictator/constant/majority-of-3
examples, and scale arithmetic.
-/

namespace InfluenceSensitivitySubcases

open Finset

variable {n : ℕ} (f : (Fin n → Bool) → Bool)

/-- Flip coordinate `i` of `x`. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Monotonicity in the pointwise order. -/
def MonotoneFn : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
    f x = true → f y = true

/-- Number of sensitive coordinates at `x`. -/
def sensAt (x : Fin n → Bool) : ℕ :=
  (univ.filter (fun i => f (flip x i) ≠ f x)).card

/-- Number of inputs at which coordinate `i` is sensitive. -/
def inflCount (i : Fin n) : ℕ :=
  (univ.filter (fun x => f (flip x i) ≠ f x)).card

/-- Total influence as a rational: average sensitivity. -/
def totalInfluence : ℚ :=
  (∑ x : Fin n → Bool, (sensAt f x : ℚ)) / 2 ^ n

theorem flip_flip (x : Fin n → Bool) (i : Fin n) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem flip_apply_self (x : Fin n → Bool) (i : Fin n) :
    flip x i i = !(x i) := by
  simp [flip]

theorem flip_apply_ne (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, Function.update_of_ne h]

theorem sensAt_le (x : Fin n → Bool) : sensAt f x ≤ n := by
  unfold sensAt
  calc (univ.filter (fun i => f (flip x i) ≠ f x)).card
      ≤ univ.card := card_filter_le _ _
    _ = n := by simp

theorem inflCount_le (i : Fin n) : inflCount f i ≤ 2 ^ n := by
  unfold inflCount
  calc (univ.filter (fun x => f (flip x i) ≠ f x)).card
      ≤ (univ : Finset (Fin n → Bool)).card := card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Sum of sensitivities equals sum of influence counts. -/
theorem sum_sensAt_eq_sum_inflCount :
    ∑ x : Fin n → Bool, sensAt f x = ∑ i, inflCount f i := by
  unfold sensAt inflCount
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem totalInfluence_nonneg : 0 ≤ totalInfluence f := by
  unfold totalInfluence
  positivity

/-- The trivial linear bound: total influence is at most any
uniform bound on sensitivity. -/
theorem totalInfluence_le_of_sens_le {s : ℕ}
    (hs : ∀ x, sensAt f x ≤ s) : totalInfluence f ≤ s := by
  unfold totalInfluence
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ n)]
  calc ∑ x : Fin n → Bool, (sensAt f x : ℚ)
      ≤ ∑ _x : Fin n → Bool, (s : ℚ) := by
        apply sum_le_sum
        intro x _
        exact_mod_cast hs x
    _ = s * 2 ^ n := by simp; ring

theorem totalInfluence_le_n : totalInfluence f ≤ n :=
  totalInfluence_le_of_sens_le f (fun x => sensAt_le f x)

/-- In a monotone function a sensitive coordinate pointing up
crosses from false to true. -/
theorem monotone_sensitive_up (hf : MonotoneFn f)
    {x : Fin n → Bool} {i : Fin n} (hi : x i = false)
    (hs : f (flip x i) ≠ f x) :
    f x = false ∧ f (flip x i) = true := by
  have hle : ∀ j, x j = true → flip x i j = true := by
    intro j hj
    by_cases h : j = i
    · subst h; rw [hi] at hj; exact absurd hj (by simp)
    · rw [flip_apply_ne x h]; exact hj
  cases hx : f x with
  | false =>
      refine ⟨rfl, ?_⟩
      cases hf' : f (flip x i) with
      | false => exact absurd (by rw [hx, hf']) hs
      | true => rfl
  | true =>
      have := hf x (flip x i) hle hx
      exact absurd (by rw [hx, this]) hs

/-- Dually, a sensitive coordinate pointing down crosses from
true to false. -/
theorem monotone_sensitive_down (hf : MonotoneFn f)
    {x : Fin n → Bool} {i : Fin n} (hi : x i = true)
    (hs : f (flip x i) ≠ f x) :
    f x = true ∧ f (flip x i) = false := by
  have hle : ∀ j, flip x i j = true → x j = true := by
    intro j hj
    by_cases h : j = i
    · subst h; exact hi
    · rw [flip_apply_ne x h] at hj; exact hj
  cases hx : f x with
  | true =>
      refine ⟨rfl, ?_⟩
      cases hf' : f (flip x i) with
      | true => exact absurd (by rw [hx, hf']) hs
      | false => rfl
  | false =>
      cases hf' : f (flip x i) with
      | false => exact absurd (by rw [hx, hf']) hs
      | true =>
          have := hf (flip x i) x hle hf'
          rw [hx] at this; exact absurd this (by simp)

theorem monotone_const (c : Bool) :
    MonotoneFn (fun _ : Fin n → Bool => c) := by
  intro x y _ h; exact h

theorem sensAt_const (c : Bool) (x : Fin n → Bool) :
    sensAt (fun _ : Fin n → Bool => c) x = 0 := by
  simp [sensAt]

theorem totalInfluence_const (c : Bool) :
    totalInfluence (fun _ : Fin n → Bool => c) = 0 := by
  simp [totalInfluence, sensAt_const]

theorem monotone_dictator (i : Fin n) :
    MonotoneFn (fun x : Fin n → Bool => x i) := by
  intro x y hle h
  exact hle i h

theorem sensAt_dictator (i : Fin n) (x : Fin n → Bool) :
    sensAt (fun y : Fin n → Bool => y i) x = 1 := by
  unfold sensAt
  have : univ.filter (fun j =>
      (fun y : Fin n → Bool => y i) (flip x j) ≠
        (fun y : Fin n → Bool => y i) x) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hji
      apply h
      show flip x j i = x i
      exact flip_apply_ne x (Ne.symm hji)
    · intro h; rw [h]
      show flip x i i ≠ x i
      rw [flip_apply_self]
      cases x i <;> simp
  rw [this]; simp

theorem totalInfluence_dictator (i : Fin n) :
    totalInfluence (fun y : Fin n → Bool => y i) = 1 := by
  unfold totalInfluence
  simp [sensAt_dictator]

/-- Majority of three: sensitivity at most two everywhere. -/
def maj3 : (Fin 3 → Bool) → Bool :=
  fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

theorem monotone_maj3 : MonotoneFn maj3 := by
  intro x y hle h
  have h0 : x 0 = true → y 0 = true := hle 0
  have h1 : x 1 = true → y 1 = true := hle 1
  have h2 : x 2 = true → y 2 = true := hle 2
  unfold maj3 at h ⊢
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp_all

theorem sensAt_maj3_le (x : Fin 3 → Bool) : sensAt maj3 x ≤ 2 := by
  revert x
  decide +kernel

theorem totalInfluence_maj3 : totalInfluence maj3 = 3 / 2 := by
  unfold totalInfluence sensAt maj3 flip
  decide +kernel

/-- Scale arithmetic: the majority-of-three example has
influence `3/2` at sensitivity bound `2`, and `3/2 ≤ 2`. -/
theorem scale_window : (3 : ℚ) / 2 ≤ 2 ∧ (2 : ℚ) ^ 2 = 4 := by
  norm_num

theorem main_subcase :
    (∀ x : Fin 3 → Bool, sensAt maj3 x ≤ 2) ∧
    totalInfluence maj3 = 3 / 2 ∧
    MonotoneFn maj3 :=
  ⟨sensAt_maj3_le, totalInfluence_maj3, monotone_maj3⟩

#print axioms flip_flip
#print axioms sensAt_le
#print axioms inflCount_le
#print axioms sum_sensAt_eq_sum_inflCount
#print axioms totalInfluence_le_of_sens_le
#print axioms totalInfluence_le_n
#print axioms monotone_sensitive_up
#print axioms monotone_sensitive_down
#print axioms sensAt_const
#print axioms totalInfluence_const
#print axioms monotone_dictator
#print axioms sensAt_dictator
#print axioms totalInfluence_dictator
#print axioms monotone_maj3
#print axioms sensAt_maj3_le
#print axioms totalInfluence_maj3
#print axioms scale_window
#print axioms main_subcase

end InfluenceSensitivitySubcases
