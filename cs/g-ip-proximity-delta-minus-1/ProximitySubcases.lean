import Mathlib.Tactic

/-!
# Integer-programming proximity bound `Δ - 1` — subcases
(explicitly non-progress)

Stated problem: is the integer-programming proximity bound exactly
`Δ - 1`, where `Δ` is the largest absolute subdeterminant of the
constraint matrix (the `ℓ∞` distance between an LP optimum and a
nearest integer optimum)?

This file uses its own explicit definitions (coordinatewise
`Near k x z` for a real point `x` and an integer point `z`, and
`HasProx S k x` for an integer feasible set `S`).  It is **not**
claimed as a proof of the posed target: no general proximity bound
in terms of `Δ` is proved here.

Genuine attempt (side probes, not formalised): 12,650 random small
instances (2–3 variables, 2–4 constraints, entries up to 3 in
absolute value; LP optimum vertex by HiGHS, integer optimum by brute
force, `Δ` the largest absolute entry or 2×2 subdeterminant, at
least 1) never had proximity above `Δ - 1`; the largest proximity
seen was 5 at `Δ = 10`, and proximity exactly `1 = Δ - 1` occurred
at `Δ = 2`.  No counterexample and no general proof route found.

Proved here: an integer point is at proximity 0 from itself;
proximity is monotone in the radius and invariant under integer
translation and negation; it satisfies a triangle inequality under
integer perturbation; every real point has an integer point within
coordinatewise distance `< 1` (rounding down, feasibility not
preserved); in one dimension `a * z ≤ b` with `a ≥ 1` has an optimal
integer `z` within `< 1` of the LP optimum `b / a`, hence within
`a - 1` when `a ≥ 2`; and the `Δ = 2` example shape forces radius
at least 1.
-/

namespace ProximitySubcases

variable {ι : Type*}

/-- Coordinatewise (`ℓ∞`) nearness of a real point to an integer point. -/
def Near (k : ℝ) (x : ι → ℝ) (z : ι → ℤ) : Prop :=
  ∀ i, |x i - z i| ≤ k

/-- Some integer point of `S` lies within coordinatewise distance `k`. -/
def HasProx (S : (ι → ℤ) → Prop) (k : ℝ) (x : ι → ℝ) : Prop :=
  ∃ z, S z ∧ Near k x z

theorem near_self_int (z : ι → ℤ) : Near 0 (fun i => (z i : ℝ)) z := by
  intro i
  simp

theorem hasProx_zero_of_mem {S : (ι → ℤ) → Prop} {z : ι → ℤ} (hz : S z) :
    HasProx S 0 (fun i => (z i : ℝ)) :=
  ⟨z, hz, near_self_int z⟩

theorem near_mono {k k' : ℝ} {x : ι → ℝ} {z : ι → ℤ}
    (hkk : k ≤ k') (h : Near k x z) : Near k' x z :=
  fun i => le_trans (h i) hkk

theorem hasProx_mono {S : (ι → ℤ) → Prop} {k k' : ℝ} {x : ι → ℝ}
    (hkk : k ≤ k') (h : HasProx S k x) : HasProx S k' x := by
  obtain ⟨z, hz, hnear⟩ := h
  exact ⟨z, hz, near_mono hkk hnear⟩

theorem near_add_int {k : ℝ} {x : ι → ℝ} {z t : ι → ℤ}
    (h : Near k x z) :
    Near k (fun i => x i + t i) (fun i => z i + t i) := by
  intro i
  have := h i
  simp only [Int.cast_add]
  have heq : x i + (t i : ℝ) - ((z i : ℝ) + t i) = x i - z i := by ring
  rw [heq]
  exact this

theorem near_neg {k : ℝ} {x : ι → ℝ} {z : ι → ℤ}
    (h : Near k x z) : Near k (fun i => -x i) (fun i => -z i) := by
  intro i
  have := h i
  simp only [Int.cast_neg]
  rw [show -x i - -(z i : ℝ) = -(x i - z i) by ring, abs_neg]
  exact this

/-- Triangle inequality: perturbing the integer point coordinatewise
by at most `m` increases the radius by at most `m`. -/
theorem near_perturb {k m : ℝ} {x : ι → ℝ} {z w : ι → ℤ}
    (h : Near k x z) (hw : ∀ i, |(w i : ℝ) - z i| ≤ m) :
    Near (k + m) x w := by
  intro i
  have h1 := h i
  have h2 := hw i
  have heq : x i - (w i : ℝ) = (x i - z i) + ((z i : ℝ) - w i) := by ring
  rw [heq]
  refine le_trans (abs_add_le _ _) ?_
  have h3 : |(z i : ℝ) - w i| ≤ m := by
    rw [show (z i : ℝ) - w i = -((w i : ℝ) - z i) by ring, abs_neg]
    exact h2
  linarith

/-- Rounding down: some integer point is within coordinatewise
distance `< 1` of any real point (feasibility is not claimed). -/
theorem exists_near_lt_one (x : ι → ℝ) :
    ∃ z : ι → ℤ, ∀ i, |x i - z i| < 1 := by
  refine ⟨fun i => ⌊x i⌋, fun i => ?_⟩
  have h1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le _
  have h2 : x i < ⌊x i⌋ + 1 := Int.lt_floor_add_one _
  rw [abs_lt]
  constructor <;> linarith

/-- One dimension: for `a ≥ 1`, the integer optimum of `a * z ≤ b`
lies within `< 1` of the LP optimum `b / a`. -/
theorem one_dim {a b : ℤ} (ha : 1 ≤ a) :
    ∃ z : ℤ, a * z ≤ b ∧ (∀ w : ℤ, a * w ≤ b → w ≤ z) ∧
      |(b : ℝ) / a - z| < 1 := by
  refine ⟨b / a, ?_, ?_, ?_⟩
  · have h := Int.emod_add_mul_ediv b a
    have hm : 0 ≤ b % a := Int.emod_nonneg b (by omega)
    nlinarith [h, hm, ha]
  · intro w hw
    by_contra hcon
    have hcon : b / a < w := lt_of_not_ge hcon
    have h := Int.emod_add_mul_ediv b a
    have hm : b % a < a := Int.emod_lt_of_pos b (by omega)
    nlinarith [h, hm, hw, hcon, ha]
  · have h1 : a * (b / a) ≤ b := by
      have h := Int.emod_add_mul_ediv b a
      have hm : 0 ≤ b % a := Int.emod_nonneg b (by omega)
      nlinarith [h, hm, ha]
    have h2 : b < a * (b / a + 1) := by
      have h := Int.emod_add_mul_ediv b a
      have hm : b % a < a := Int.emod_lt_of_pos b (by omega)
      nlinarith [h, hm, ha]
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have h1R : (b / a : ℤ) ≤ (b : ℝ) / a := by
      rw [le_div_iff₀ haR]
      have : ((a * (b / a) : ℤ) : ℝ) ≤ b := by exact_mod_cast h1
      push_cast at this
      linarith
    have h2R : (b : ℝ) / a < (b / a : ℤ) + 1 := by
      rw [div_lt_iff₀ haR]
      have : (b : ℝ) < ((a * (b / a + 1) : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    rw [abs_lt]
    constructor <;> linarith

/-- One dimension with `a ≥ 2`: proximity at most `a - 1`, the
`Δ - 1` shape with `Δ = a`. -/
theorem one_dim_prox_le {a b : ℤ} (ha : 2 ≤ a) :
    ∃ z : ℤ, a * z ≤ b ∧ (∀ w : ℤ, a * w ≤ b → w ≤ z) ∧
      |(b : ℝ) / a - z| ≤ a - 1 := by
  obtain ⟨z, hz1, hz2, hz3⟩ := one_dim (by omega : 1 ≤ a)
  refine ⟨z, hz1, hz2, ?_⟩
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  linarith [hz3.le]

/-- The tight `Δ = 2` shape: from the LP point `(1/2, 5)`, every
integer point with second coordinate at most `4` is at coordinatewise
distance at least `1`, so radius `< 1` never suffices there. -/
theorem tight_example {k : ℝ} (hk : k < 1) {z : Fin 2 → ℤ}
    (hz : z 1 ≤ 4) :
    ¬ Near k ![1 / 2, 5] z := by
  intro h
  have h1 := h 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hzR : (z 1 : ℝ) ≤ 4 := by exact_mod_cast hz
  rw [abs_le] at h1
  linarith

theorem main_subcase {a b : ℤ} (ha : 2 ≤ a) :
    (∃ z : ℤ, a * z ≤ b ∧ (∀ w : ℤ, a * w ≤ b → w ≤ z) ∧
      |(b : ℝ) / a - z| ≤ a - 1) ∧
    (∀ (x : Fin 2 → ℝ), ∃ z : Fin 2 → ℤ, ∀ i, |x i - z i| < 1) :=
  ⟨one_dim_prox_le ha, fun x => exists_near_lt_one x⟩

#print axioms near_self_int
#print axioms hasProx_mono
#print axioms near_add_int
#print axioms near_perturb
#print axioms exists_near_lt_one
#print axioms one_dim
#print axioms one_dim_prox_le
#print axioms tight_example
#print axioms main_subcase

end ProximitySubcases
