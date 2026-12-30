import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ferromagnetic spin ring subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`ferromagnetic-spin-ring-singlet-below-triplet`.  These are elementary
subcases only: magnetisation parity (the singlet sector `Sz = 0` needs
an even ring), ferromagnetic bond-diagonal energies, the exact
two-spin singlet/triplet eigenvalues of `-S₁·S₂`, total-spin
`S(S+1)` arithmetic, the one-magnon dispersion shadow `1 - cos θ`,
and the catalogue/own-diagonalisation gap arithmetic.  They do not
prove that the lowest singlet lies below the lowest triplet in even
ferromagnetic Heisenberg rings.
-/

namespace FerroRingSubcases

/-- Spin value of a site: `+1` for up, `-1` for down (twice `Sᶻ`). -/
def spinVal (b : Bool) : ℤ := if b then 1 else -1

theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

theorem spinVal_abs (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

/-- Twice the total `z`-magnetisation of a configuration. -/
def sz2 {n : ℕ} (c : Fin n → Bool) : ℤ := ∑ i, spinVal (c i)

theorem sz2_abs_le {n : ℕ} (c : Fin n → Bool) : |sz2 c| ≤ n := by
  unfold sz2
  calc |∑ i, spinVal (c i)| ≤ ∑ i, |spinVal (c i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = n := by simp [spinVal_abs]

/-- Magnetisation parity: `sz2 c ≡ n (mod 2)`. -/
theorem sz2_mod_two {n : ℕ} (c : Fin n → Bool) : sz2 c % 2 = n % 2 := by
  unfold sz2
  have h : ∀ i : Fin n, spinVal (c i) % 2 = 1 := by
    intro i; cases c i <;> simp [spinVal]
  rw [Finset.sum_int_mod]
  simp [h]

/-- A configuration in the singlet sector `Sz = 0` forces the ring to
be even: singlets only live on even rings. -/
theorem even_of_sz2_eq_zero {n : ℕ} (c : Fin n → Bool) (h : sz2 c = 0) :
    Even n := by
  have := sz2_mod_two c
  rw [h] at this
  simp at this
  rw [Nat.even_iff]
  omega

/-- Flipping two opposite spins preserves magnetisation (the flip term
of the Heisenberg interaction stays inside an `Sz` sector). -/
theorem sz2_flip_pair {n : ℕ} (c : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (_hopp : c j = !(c i)) :
    sz2 (Function.update (Function.update c i (c j)) j (c i)) = sz2 c := by
  have hd : Function.update (Function.update c i (c j)) j (c i)
      = c ∘ Equiv.swap i j := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [Function.update_of_ne hij, Equiv.swap_apply_left]
    · by_cases hk2 : k = j
      · subst hk2; simp [Equiv.swap_apply_right]
      · simp [Function.update_of_ne hk, Function.update_of_ne hk2,
          Equiv.swap_apply_of_ne_of_ne hk hk2]
  unfold sz2
  rw [hd]
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => spinVal (c k))

/-- Ferromagnetic bond-diagonal energy `-(Sᶻᵢ Sᶻⱼ)` for one bond. -/
def bondDiag (a b : Bool) : ℚ := -(spinVal a * spinVal b : ℤ) / 4

theorem bondDiag_of_eq {a b : Bool} (h : a = b) : bondDiag a b = -1 / 4 := by
  subst h; cases a <;> simp [bondDiag, spinVal]

theorem bondDiag_of_ne {a b : Bool} (h : a ≠ b) : bondDiag a b = 1 / 4 := by
  cases a <;> cases b <;> simp_all [bondDiag, spinVal]

theorem bondDiag_ge (a b : Bool) : -1 / 4 ≤ bondDiag a b := by
  by_cases h : a = b
  · rw [bondDiag_of_eq h]
  · rw [bondDiag_of_ne h]; norm_num

theorem bondDiag_le (a b : Bool) : bondDiag a b ≤ 1 / 4 := by
  by_cases h : a = b
  · rw [bondDiag_of_eq h]; norm_num
  · rw [bondDiag_of_ne h]

/-- Diagonal energy of a bond list is at least `-m/4`: the fully
polarised configuration minimises the diagonal part. -/
theorem sum_bondDiag_ge {m : ℕ} (a b : Fin m → Bool) :
    -(m : ℚ) / 4 ≤ ∑ i, bondDiag (a i) (b i) := by
  calc -(m : ℚ) / 4 = ∑ _i : Fin m, (-1 / 4 : ℚ) := by
        simp [Finset.sum_const, Finset.card_univ]; ring
    _ ≤ ∑ i, bondDiag (a i) (b i) :=
        Finset.sum_le_sum fun i _ => bondDiag_ge _ _

theorem sum_bondDiag_le {m : ℕ} (a b : Fin m → Bool) :
    ∑ i, bondDiag (a i) (b i) ≤ m / 4 := by
  calc ∑ i, bondDiag (a i) (b i) ≤ ∑ _i : Fin m, (1 / 4 : ℚ) :=
        Finset.sum_le_sum fun i _ => bondDiag_le _ _
    _ = m / 4 := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- All bonds aligned: diagonal energy exactly `-m/4` (the
ferromagnetic ground-state energy of an `m`-bond ring). -/
theorem sum_bondDiag_aligned {m : ℕ} (a : Fin m → Bool) :
    ∑ i, bondDiag (a i) (a i) = -(m : ℚ) / 4 := by
  simp [bondDiag_of_eq rfl, Finset.sum_const, Finset.card_univ]
  ring

/-- The two-spin ferromagnetic operator `-S₁·S₂` in the basis
`↑↑, ↑↓, ↓↑, ↓↓`, as a matrix over `ℚ`. -/
def ferro2 : Fin 4 → Fin 4 → ℚ
  | 0, 0 => -1 / 4
  | 1, 1 => 1 / 4
  | 1, 2 => -1 / 2
  | 2, 1 => -1 / 2
  | 2, 2 => 1 / 4
  | 3, 3 => -1 / 4
  | _, _ => 0

/-- Singlet vector `(↑↓ - ↓↑)/√2`, unnormalised. -/
def singletVec : Fin 4 → ℚ := ![0, 1, -1, 0]

/-- Triplet `m = 0` vector `(↑↓ + ↓↑)/√2`, unnormalised. -/
def tripletVec : Fin 4 → ℚ := ![0, 1, 1, 0]

/-- The singlet is an eigenvector of `-S₁·S₂` with eigenvalue `3/4`:
a single ferromagnetic bond penalises the singlet. -/
theorem ferro2_singlet :
    (fun i => ∑ j, ferro2 i j * singletVec j) = fun i => (3 / 4) * singletVec i := by
  funext i
  fin_cases i <;>
    simp [ferro2, singletVec, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- The triplet `m = 0` state has eigenvalue `-1/4`. -/
theorem ferro2_triplet :
    (fun i => ∑ j, ferro2 i j * tripletVec j) = fun i => (-1 / 4) * tripletVec i := by
  funext i
  fin_cases i <;>
    simp [ferro2, tripletVec, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- The polarised triplet states `↑↑` and `↓↓` have eigenvalue `-1/4`. -/
theorem ferro2_polarised :
    ((fun i => ∑ j, ferro2 i j * (![1, 0, 0, 0] : Fin 4 → ℚ) j)
      = fun i => (-1 / 4) * (![1, 0, 0, 0] : Fin 4 → ℚ) i) ∧
    ((fun i => ∑ j, ferro2 i j * (![0, 0, 0, 1] : Fin 4 → ℚ) j)
      = fun i => (-1 / 4) * (![0, 0, 0, 1] : Fin 4 → ℚ) i) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [ferro2, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

/-- On one bond the singlet sits exactly `1` above the triplet: the
local shadow that the ring statement must overcome globally. -/
theorem singlet_above_triplet_one_bond : (3 / 4 : ℚ) - (-1 / 4) = 1 := by
  norm_num

/-- Total-spin eigenvalue `S(S+1)`. -/
def spinSq (s : ℚ) : ℚ := s * (s + 1)

theorem spinSq_singlet : spinSq 0 = 0 := by norm_num [spinSq]

theorem spinSq_triplet : spinSq 1 = 2 := by norm_num [spinSq]

theorem spinSq_mono {s t : ℚ} (hs : 0 ≤ s) (h : s ≤ t) :
    spinSq s ≤ spinSq t := by
  unfold spinSq
  nlinarith

/-- `S ≤ n/2` bounds `S(S+1) ≤ (n/2)(n/2+1)` for an `n`-site ring. -/
theorem spinSq_le_of_le {s : ℚ} {n : ℕ} (hs : 0 ≤ s) (h : s ≤ n / 2) :
    spinSq s ≤ (n / 2) * (n / 2 + 1) :=
  spinSq_mono hs h

/-- One-magnon dispersion shadow: gap `1 - cos θ` above the
ferromagnetic ground multiplet. -/
noncomputable def magnonGap (θ : ℝ) : ℝ := 1 - Real.cos θ

theorem magnonGap_nonneg (θ : ℝ) : 0 ≤ magnonGap θ := by
  unfold magnonGap
  have := Real.cos_le_one θ
  linarith

theorem magnonGap_le_two (θ : ℝ) : magnonGap θ ≤ 2 := by
  unfold magnonGap
  have := Real.neg_one_le_cos θ
  linarith

theorem magnonGap_zero : magnonGap 0 = 0 := by simp [magnonGap]

theorem magnonGap_pi : magnonGap Real.pi = 2 := by
  unfold magnonGap
  rw [Real.cos_pi]
  norm_num

theorem magnonGap_even (θ : ℝ) : magnonGap (-θ) = magnonGap θ := by
  simp [magnonGap, Real.cos_neg]

theorem magnonGap_eq_two_sin_sq (θ : ℝ) :
    magnonGap θ = 2 * Real.sin (θ / 2) ^ 2 := by
  unfold magnonGap
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  linarith

/-- Catalogue gap arithmetic (exact diagonalisation, gaps above the
ground state): at `L = 6` the singlet gap `0.69722` is below the
triplet gap `0.71922`; at `L = 20`, `0.23203` below `0.23377`. -/
theorem catalogue_gaps :
    (69722 : ℚ) / 100000 < 71922 / 100000 ∧
    (71922 : ℚ) / 100000 - 69722 / 100000 = 22 / 1000 ∧
    (23203 : ℚ) / 100000 < 23377 / 100000 ∧
    (23377 : ℚ) / 100000 - 23203 / 100000 = 174 / 100000 := by
  norm_num

/-- Own diagonalisation table arithmetic: the triplet-minus-singlet
gap difference shrinks over even rings `L = 6, 8, 10, 12, 14`
(`0.02200, 0.01478, 0.00947, 0.00628, 0.00433`), all positive,
while at `L = 4` it is negative (`2 - 3 = -1`). -/
theorem gap_difference_table :
    (0 : ℚ) < 433 / 100000 ∧
    (433 : ℚ) / 100000 < 628 / 100000 ∧
    (628 : ℚ) / 100000 < 947 / 100000 ∧
    (947 : ℚ) / 100000 < 1478 / 100000 ∧
    (1478 : ℚ) / 100000 < 2200 / 100000 ∧
    (2 : ℚ) - 3 = -1 := by
  norm_num

/-- Scale arithmetic: sector dimension `choose n (n/2)` is positive,
and the magnon gap at the smallest nonzero ring momentum shrinks
like `2π²/L²` — here only the elementary bound `1 - cos θ ≤ θ²/2`
shadow at the level of the half-angle form. -/
theorem scale_window (n : ℕ) : 0 < n.choose (n / 2) ∧ (2 : ℚ) ^ 2 = 4 := by
  exact ⟨Nat.choose_pos (Nat.div_le_self n 2), by norm_num⟩

theorem main_subcase :
    (∀ {n : ℕ} (c : Fin n → Bool), sz2 c = 0 → Even n) ∧
    (∀ {m : ℕ} (a b : Fin m → Bool), -(m : ℚ) / 4 ≤ ∑ i, bondDiag (a i) (b i)) ∧
    (fun i => ∑ j, ferro2 i j * singletVec j) = (fun i => (3 / 4) * singletVec i) ∧
    (fun i => ∑ j, ferro2 i j * tripletVec j) = (fun i => (-1 / 4) * tripletVec i) ∧
    spinSq 0 < spinSq 1 ∧
    (∀ θ : ℝ, 0 ≤ magnonGap θ ∧ magnonGap θ ≤ 2) := by
  refine ⟨fun c h => even_of_sz2_eq_zero c h, fun a b => sum_bondDiag_ge a b,
    ferro2_singlet, ferro2_triplet, by norm_num [spinSq], fun θ =>
    ⟨magnonGap_nonneg θ, magnonGap_le_two θ⟩⟩

#print axioms sz2_abs_le
#print axioms sz2_mod_two
#print axioms even_of_sz2_eq_zero
#print axioms sz2_flip_pair
#print axioms bondDiag_of_eq
#print axioms bondDiag_of_ne
#print axioms sum_bondDiag_ge
#print axioms sum_bondDiag_le
#print axioms sum_bondDiag_aligned
#print axioms ferro2_singlet
#print axioms ferro2_triplet
#print axioms ferro2_polarised
#print axioms singlet_above_triplet_one_bond
#print axioms spinSq_mono
#print axioms spinSq_le_of_le
#print axioms magnonGap_nonneg
#print axioms magnonGap_le_two
#print axioms magnonGap_pi
#print axioms magnonGap_eq_two_sin_sq
#print axioms catalogue_gaps
#print axioms gap_difference_table
#print axioms scale_window
#print axioms main_subcase

end FerroRingSubcases
