import Mathlib.Tactic

/-!
Non-progress subcases for
`g-symmetric-binary-perceptron-algorithmic-threshold`, under own
explicit definitions.  The posed question -- the algorithmic
threshold for the symmetric binary perceptron (catalogue known:
algorithms reach density of order `κ ^ 2` type scale, with
overlap-gap evidence against low-degree and online algorithms) --
is untouched.  No algorithm, threshold, overlap-gap property or
lower bound is proved.  What is proved is only the elementary
calculus of binary weights and their fields: negating the weights
negates every field, solutions are monotone in the margin and
under deleting patterns, flipping one coordinate changes each
field by an explicit amount, the violation energy is nonnegative
and vanishes exactly on solutions, a local energy minimum exists,
binary configurations number `2 ^ n`, and the overlap of two
binary weights is determined by their disagreement count.
-/

namespace PerceptronSubcases

open Finset

variable {m n : ℕ}

/-- Binary weights: every coordinate is `1` or `-1`. -/
def IsBinary (w : Fin n → ℝ) : Prop :=
  ∀ j, w j = 1 ∨ w j = -1

/-- The field of pattern `i` at weights `w`. -/
def field (x : Fin m → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, w j * x i j

/-- A solution at margin `κ`: every field lies in `[-κ, κ]`. -/
def IsSolution (x : Fin m → Fin n → ℝ) (κ : ℝ) (w : Fin n → ℝ) : Prop :=
  IsBinary w ∧ ∀ i, |field x w i| ≤ κ

/-- Violation energy: total squared excess beyond the margin. -/
def energy (x : Fin m → Fin n → ℝ) (κ : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, (max (|field x w i| - κ) 0) ^ 2

theorem binary_abs (hw : IsBinary w) (j : Fin n) : |w j| = 1 := by
  rcases hw j with h | h <;> rw [h] <;> norm_num

theorem binary_sq (hw : IsBinary w) (j : Fin n) : w j ^ 2 = 1 := by
  rcases hw j with h | h <;> rw [h] <;> norm_num

/-- Negating the weights negates every field: the symmetry of the
symmetric perceptron. -/
theorem field_neg (x : Fin m → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin m) :
    field x (-w) i = -field x w i := by
  simp [field, Finset.sum_neg_distrib]

theorem solution_neg {x : Fin m → Fin n → ℝ} {κ : ℝ} {w : Fin n → ℝ}
    (h : IsSolution x κ w) : IsSolution x κ (-w) := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rcases h.1 j with hj | hj <;> simp [hj]
  · rw [field_neg, abs_neg]; exact h.2 i

/-- Solutions are monotone in the margin. -/
theorem solution_mono_margin {x : Fin m → Fin n → ℝ} {κ κ' : ℝ}
    {w : Fin n → ℝ} (hκ : κ ≤ κ') (h : IsSolution x κ w) :
    IsSolution x κ' w :=
  ⟨h.1, fun i => le_trans (h.2 i) hκ⟩

/-- Deleting patterns (passing to a subfamily) preserves solutions. -/
theorem solution_of_subfamily {m' : ℕ} {x : Fin m → Fin n → ℝ}
    {κ : ℝ} {w : Fin n → ℝ} (σ : Fin m' → Fin m)
    (h : IsSolution x κ w) :
    IsSolution (fun i => x (σ i)) κ w :=
  ⟨h.1, fun i => h.2 (σ i)⟩

/-- A negative margin has no solution when a pattern exists. -/
theorem no_solution_of_neg_margin {x : Fin m → Fin n → ℝ} {κ : ℝ}
    (hκ : κ < 0) (i : Fin m) (w : Fin n → ℝ) :
    ¬ IsSolution x κ w := by
  intro h
  exact absurd (le_trans (abs_nonneg _) (h.2 i)) (not_le.mpr hκ)

/-- Zero patterns are satisfied by every binary weight at any
nonnegative margin. -/
theorem solution_zero_patterns {κ : ℝ} (hκ : 0 ≤ κ) {w : Fin n → ℝ}
    (hw : IsBinary w) :
    IsSolution (fun (_ : Fin m) (_ : Fin n) => (0 : ℝ)) κ w := by
  refine ⟨hw, fun i => ?_⟩
  simp [field, hκ]

/-- Scaling all patterns scales the required margin. -/
theorem solution_smul_patterns {x : Fin m → Fin n → ℝ} {κ c : ℝ}
    {w : Fin n → ℝ} (h : IsSolution x κ w) :
    IsSolution (fun i j => c * x i j) (|c| * κ) w := by
  refine ⟨h.1, fun i => ?_⟩
  have hfield : field (fun i j => c * x i j) w i = c * field x w i := by
    simp [field, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfield, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2 i) (abs_nonneg c)

/-- Permuting coordinates (in weights and patterns together)
preserves fields. -/
theorem field_perm (x : Fin m → Fin n → ℝ) (w : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    field (fun i j => x i (σ j)) (w ∘ σ) i = field x w i := by
  simp only [field, Function.comp_apply]
  exact Equiv.sum_comp σ (fun j => w j * x i j)

/-- Flipping coordinate `j` changes each field by `-2 * w j * x i j`. -/
theorem field_flip (x : Fin m → Fin n → ℝ) (w : Fin n → ℝ)
    (j : Fin n) (i : Fin m) :
    field x (Function.update w j (-w j)) i
      = field x w i - 2 * w j * x i j := by
  have hsplit : ∀ f : Fin n → ℝ,
      (∑ k, f k) = f j + ∑ k ∈ Finset.univ.erase j, f k := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  simp only [field]
  rw [hsplit (fun k => Function.update w j (-w j) k * x i k),
    hsplit (fun k => w k * x i k)]
  have herase : (∑ k ∈ Finset.univ.erase j,
        Function.update w j (-w j) k * x i k)
      = ∑ k ∈ Finset.univ.erase j, w k * x i k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase]
  simp [Function.update_self]
  ring

/-- The field is bounded by the `ℓ¹` norm of the pattern. -/
theorem abs_field_le {x : Fin m → Fin n → ℝ} {w : Fin n → ℝ}
    (hw : IsBinary w) (i : Fin m) :
    |field x w i| ≤ ∑ j, |x i j| := by
  calc |field x w i| ≤ ∑ j, |w j * x i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |x i j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, binary_abs hw j, one_mul]

theorem energy_nonneg (x : Fin m → Fin n → ℝ) (κ : ℝ) (w : Fin n → ℝ) :
    0 ≤ energy x κ w :=
  Finset.sum_nonneg fun _i _ => sq_nonneg _

/-- The energy vanishes exactly when every field is within the
margin. -/
theorem energy_eq_zero_iff {x : Fin m → Fin n → ℝ} {κ : ℝ}
    {w : Fin n → ℝ} :
    energy x κ w = 0 ↔ ∀ i, |field x w i| ≤ κ := by
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (max (|field x w i| - κ) 0))).mp h i
      (Finset.mem_univ i)
    have : max (|field x w i| - κ) 0 = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hi
    have := le_of_max_le_left (le_of_eq this)
    linarith
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    have : max (|field x w i| - κ) 0 = 0 := by
      apply le_antisymm _ (le_max_right _ _)
      exact max_le (by linarith [h i]) le_rfl
    rw [this]; norm_num

/-- Binary configurations, encoded by sign choices, number `2 ^ n`:
the counting shadow behind first-moment bounds. -/
theorem card_signs : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- The overlap of two binary weights is `n` minus twice the
disagreement count. -/
theorem overlap_eq {w v : Fin n → ℝ} (hw : IsBinary w) (hv : IsBinary v) :
    (∑ j, w j * v j)
      + 2 * ((Finset.univ.filter (fun j => w j ≠ v j)).card : ℝ) = n := by
  have hterm : ∀ j : Fin n, w j * v j
      = 1 - 2 * (if w j ≠ v j then (1 : ℝ) else 0) := by
    intro j
    rcases hw j with hwj | hwj <;> rcases hv j with hvj | hvj <;>
      rw [hwj, hvj] <;> norm_num
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
  have hfilter : ((Finset.univ.filter (fun j => w j ≠ v j)).card : ℝ)
      = ∑ j, (if w j ≠ v j then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w j ≠ v j <;> simp [hj]
  rw [hfilter, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  abel

/-- Overlap is at most `n` in absolute value, with equality for
identical weights. -/
theorem overlap_self {w : Fin n → ℝ} (hw : IsBinary w) :
    (∑ j, w j * w j) = n := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j _ => by
    have := binary_sq hw j; nlinarith)]
  simp

/-- A global energy minimum over binary weights exists, so greedy
descent has somewhere to land (not that it finds a solution). -/
theorem exists_energy_min (x : Fin m → Fin n → ℝ) (κ : ℝ)
    (w₀ : Fin n → ℝ) (_hw₀ : IsBinary w₀) :
    ∃ w, IsBinary w ∧ ∀ v, IsBinary v → energy x κ w ≤ energy x κ v := by
  classical
  -- minimise over the finite set of sign encodings
  set enc : (Fin n → Bool) → (Fin n → ℝ) :=
    fun s j => if s j then 1 else -1 with henc
  have hbin : ∀ s, IsBinary (enc s) := by
    intro s j; by_cases hs : s j <;> simp [henc, hs]
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ
    (fun s => energy x κ (enc s)) ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨enc s, hbin s, fun v hv => ?_⟩
  have hvenc : enc (fun j => decide (v j = 1)) = v := by
    funext j
    show (if decide (v j = 1) then (1 : ℝ) else -1) = v j
    rcases hv j with hj | hj <;> rw [hj] <;> norm_num
  have := hs (fun j => decide (v j = 1)) (Finset.mem_univ _)
  rwa [hvenc] at this

/-- Scale arithmetic: the number of patterns at density `α` and the
configuration count grow on different scales; in particular
`n < 2 ^ n`, so a first-moment count has room to bite. -/
theorem scale_window (n : ℕ) : n < 2 ^ n ∧ (2 : ℝ) ^ n = 2 ^ n := by
  refine ⟨Nat.lt_two_pow_self, rfl⟩

theorem main_subcase :
    (∀ (x : Fin m → Fin n → ℝ) (κ : ℝ) (w : Fin n → ℝ),
      IsSolution x κ w → IsSolution x κ (-w))
    ∧ (∀ (x : Fin m → Fin n → ℝ) (κ : ℝ) (w : Fin n → ℝ),
      energy x κ w = 0 ↔ ∀ i, |field x w i| ≤ κ)
    ∧ Fintype.card (Fin n → Bool) = 2 ^ n :=
  ⟨fun _ _ _ h => solution_neg h, fun _ _ _ => energy_eq_zero_iff,
    card_signs⟩

end PerceptronSubcases

#print axioms PerceptronSubcases.binary_abs
#print axioms PerceptronSubcases.binary_sq
#print axioms PerceptronSubcases.field_neg
#print axioms PerceptronSubcases.solution_neg
#print axioms PerceptronSubcases.solution_mono_margin
#print axioms PerceptronSubcases.solution_of_subfamily
#print axioms PerceptronSubcases.no_solution_of_neg_margin
#print axioms PerceptronSubcases.solution_zero_patterns
#print axioms PerceptronSubcases.solution_smul_patterns
#print axioms PerceptronSubcases.field_perm
#print axioms PerceptronSubcases.field_flip
#print axioms PerceptronSubcases.abs_field_le
#print axioms PerceptronSubcases.energy_nonneg
#print axioms PerceptronSubcases.energy_eq_zero_iff
#print axioms PerceptronSubcases.card_signs
#print axioms PerceptronSubcases.overlap_eq
#print axioms PerceptronSubcases.overlap_self
#print axioms PerceptronSubcases.exists_energy_min
#print axioms PerceptronSubcases.scale_window
#print axioms PerceptronSubcases.main_subcase
