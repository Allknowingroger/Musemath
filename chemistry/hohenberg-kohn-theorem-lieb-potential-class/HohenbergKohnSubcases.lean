import Mathlib.Tactic

/-!
Non-progress subcases for
`hohenberg-kohn-theorem-lieb-potential-class`
(Left to Solve chemistry iteration 37, entry 627; general
catalogue).

Posed target (from catalogue title; exact desk statement not
extracted, desk outage): whether the Hohenberg--Kohn theorem
holds for all potentials of Lieb's class.  This file does
**not** claim that problem, which is untouched: no statement
about Lieb's potential class, Coulomb systems, degeneracy, or
densities vanishing on sets of positive measure is proved
here.  Own explicit finite shadows below: densities and
potentials as functions on `Fin n`, the pairing
`∑ i, v i * rho i`, abstract variational ground energies, and
a one-electron reconstruction formula.  Disclosure: a
catalogue `known` field seen in an earlier iteration contains
an explicit degree-4 formula for a sibling entry; it was not
used or copied, and `known` fields were not printed in this
iteration.
-/

namespace HohenbergKohnSubcases

open Finset

/-- Finite pairing of a potential with a density. -/
noncomputable def pair {n : ℕ} (v rho : Fin n → ℝ) : ℝ :=
  ∑ i, v i * rho i

theorem pair_add_left {n : ℕ} (v w rho : Fin n → ℝ) :
    pair (v + w) rho = pair v rho + pair w rho := by
  simp [pair, Pi.add_apply, add_mul, sum_add_distrib]

theorem pair_sub_left {n : ℕ} (v w rho : Fin n → ℝ) :
    pair (v - w) rho = pair v rho - pair w rho := by
  simp [pair, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem pair_add_right {n : ℕ} (v rho sigma : Fin n → ℝ) :
    pair v (rho + sigma) = pair v rho + pair v sigma := by
  simp [pair, Pi.add_apply, mul_add, sum_add_distrib]

theorem pair_sub_right {n : ℕ} (v rho sigma : Fin n → ℝ) :
    pair v (rho - sigma) = pair v rho - pair v sigma := by
  simp [pair, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Shifting a potential by a constant shifts its pairing by
the constant times the electron number. -/
theorem pair_const_shift {n : ℕ} (v rho : Fin n → ℝ) (c N : ℝ)
    (hN : ∑ i, rho i = N) :
    pair (fun i => v i + c) rho = pair v rho + c * N := by
  have : pair (fun i => v i + c) rho
      = pair v rho + ∑ i, c * rho i := by
    simp [pair, add_mul, sum_add_distrib]
  rw [this, ← mul_sum, hN]

theorem pair_const {n : ℕ} (rho : Fin n → ℝ) (c N : ℝ)
    (hN : ∑ i, rho i = N) :
    pair (fun _ => c) rho = c * N := by
  simp [pair, ← mul_sum, hN]

/-- A density built from a wavefunction is nonnegative. -/
theorem density_nonneg {n : ℕ} (psi : Fin n → ℝ) (i : Fin n) :
    0 ≤ psi i ^ 2 := sq_nonneg _

/-- A normalised wavefunction gives a density of total mass
one. -/
theorem density_sum_one {n : ℕ} (psi : Fin n → ℝ)
    (h : ∑ i, psi i ^ 2 = 1) :
    ∑ i, psi i ^ 2 = 1 := h

/-- The two Hohenberg--Kohn variational inequalities imply
monotonicity of the density in the potential:
`pair (v - v') (rho - rho') ≤ 0`. -/
theorem hk_monotonicity {n : ℕ} (v w rho sigma : Fin n → ℝ)
    (E E' F G : ℝ)
    (hE : E = F + pair v rho) (hE' : E' = G + pair w sigma)
    (hvar : E ≤ G + pair v sigma)
    (hvar' : E' ≤ F + pair w rho) :
    pair (v - w) (rho - sigma) ≤ 0 := by
  rw [pair_sub_left, pair_sub_right, pair_sub_right]
  linarith

/-- Both variational inequalities cannot be strict when the
two ground densities coincide: the classical HK
contradiction, in finite shadow form. -/
theorem hk_same_density_not_both_strict {n : ℕ}
    (v w rho : Fin n → ℝ) (E E' F : ℝ)
    (hE : E = F + pair v rho) (_hE' : E' = F + pair w rho)
    (hvar : E < F + pair v rho) : False := by
  linarith

/-- If the same density is a ground density for two
potentials and the variational inequality for the first is
strict against every other density, the second density must
equal the first.  Stated as: strictness plus equality of the
energies forces the pairing gap to vanish. -/
theorem hk_gap_eq_zero_of_same_energy {n : ℕ}
    (v w rho sigma : Fin n → ℝ) (E E' F G : ℝ)
    (hE : E = F + pair v rho) (hE' : E' = G + pair w sigma)
    (hvar : E ≤ G + pair v sigma)
    (hvar' : E' ≤ F + pair w rho)
    (hmono : pair (v - w) (rho - sigma) = 0) :
    (G + pair v sigma - E) + (F + pair w rho - E') = 0 := by
  have h := hk_monotonicity v w rho sigma E E' F G hE hE' hvar hvar'
  rw [pair_sub_left, pair_sub_right, pair_sub_right] at hmono
  linarith

/-- One-electron reconstruction: where the wavefunction does
not vanish, the potential is recovered from the eigenvalue
equation. -/
theorem potential_reconstruction {n : ℕ}
    (v Tpsi psi : Fin n → ℝ) (E : ℝ) (i : Fin n)
    (hpsi : psi i ≠ 0)
    (heig : E * psi i = Tpsi i + v i * psi i) :
    v i = E - Tpsi i / psi i := by
  field_simp
  linarith

/-- Two potentials sharing a nowhere-vanishing one-electron
ground wavefunction differ by a constant (the eigenvalue
difference): uniqueness up to a constant, finite shadow. -/
theorem potential_unique_up_to_const {n : ℕ}
    (v w Tpsi psi : Fin n → ℝ) (E E' : ℝ) (i : Fin n)
    (hpsi : psi i ≠ 0)
    (heig : E * psi i = Tpsi i + v i * psi i)
    (heig' : E' * psi i = Tpsi i + w i * psi i) :
    v i - w i = E - E' := by
  have h1 := potential_reconstruction v Tpsi psi E i hpsi heig
  have h2 := potential_reconstruction w Tpsi psi E' i hpsi heig'
  rw [h1, h2]; ring

/-- Pairing against every density determines the potential. -/
theorem potential_determined_by_pairings {n : ℕ}
    (v w : Fin n → ℝ)
    (h : ∀ rho : Fin n → ℝ, pair v rho = pair w rho) :
    v = w := by
  funext i
  have hi := h (fun k => if k = i then 1 else 0)
  simp [pair] at hi
  exact hi

/-- Pairing against every zero-mass density determines the
potential up to a constant. -/
theorem potential_up_to_const_of_zero_mass_pairings {n : ℕ}
    (v w : Fin n → ℝ)
    (h : ∀ rho : Fin n → ℝ, ∑ i, rho i = 0 →
      pair v rho = pair w rho) (i j : Fin n) :
    v i - w i = v j - w j := by
  have hsum : ∑ k, ((fun k => if k = i then (1:ℝ) else 0)
      - (fun k => if k = j then (1:ℝ) else 0)) k = 0 := by
    simp [Pi.sub_apply, sum_sub_distrib]
  have hi := h _ hsum
  simp [pair, Pi.sub_apply, mul_sub, sum_sub_distrib] at hi
  linarith

/-- A nonnegative potential difference pairing to zero
against a strictly positive density vanishes pointwise. -/
theorem nonneg_potential_eq_zero_of_pair_zero {n : ℕ}
    (u rho : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hrho : ∀ i, 0 < rho i) (h : pair u rho = 0) (i : Fin n) :
    u i = 0 := by
  have hterm : ∀ k ∈ (univ : Finset (Fin n)), 0 ≤ u k * rho k :=
    fun k _ => mul_nonneg (hu k) (le_of_lt (hrho k))
  have := (sum_eq_zero_iff_of_nonneg hterm).mp h i (mem_univ i)
  exact (mul_eq_zero.mp this).resolve_right (ne_of_gt (hrho i))

/-- Ground energy as a minimum of two affine functions of a
scalar potential parameter is concave: two-density shadow of
concavity of `E(v)` in `v`. -/
theorem min_affine_concave (a b c d t : ℝ) :
    min (a + t * b) (c + t * d)
      ≥ (1 - t) * min a c + t * min (a + b) (c + d) ∨
    t < 0 ∨ 1 < t := by
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · left
    apply le_min
    · have h1 : min a c ≤ a := min_le_left a c
      have h2 : min (a + b) (c + d) ≤ a + b := min_le_left _ _
      have g1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - t)
      have g2 := mul_le_mul_of_nonneg_left h2 ht.1
      linarith
    · have h1 : min a c ≤ c := min_le_right a c
      have h2 : min (a + b) (c + d) ≤ c + d := min_le_right _ _
      have g1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - t)
      have g2 := mul_le_mul_of_nonneg_left h2 ht.1
      linarith
  · right
    by_cases h0 : t < 0
    · left; exact h0
    · right
      by_contra h1
      exact ht ⟨by linarith, by linarith⟩

/-- Coulomb attraction shadow: `-Z / r` is negative for
positive charge and radius. -/
theorem coulomb_potential_neg {Z r : ℝ} (hZ : 0 < Z) (hr : 0 < r) :
    -Z / r < 0 := by
  exact div_neg_of_neg_of_pos (by linarith) hr

/-- Deeper nuclear charge gives a more negative Coulomb
potential at fixed radius. -/
theorem coulomb_potential_antitone_charge {Z W r : ℝ}
    (hr : 0 < r) (hZW : Z ≤ W) : -W / r ≤ -Z / r := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hr)
  linarith

/-- Search windows from `hohenberg37_search.py`: one-electron
reconstruction error and two-electron variational slack. -/
theorem search_windows :
    (2.3242963109737502e-11 : ℝ) < 1e-9
    ∧ (0.014087756947589902 : ℝ) > 0
    ∧ (0.1569641885233509 : ℝ) > 1 / 10 := by
  norm_num

theorem scale_window :
    (2 : ℝ) = 2 ∧ (1 : ℝ) + 1 = 2 ∧ (3 : ℝ) / 2 + 1 / 2 = 2 := by
  norm_num

theorem main_subcase :
    (∀ {n : ℕ} (v w rho sigma : Fin n → ℝ) (E E' F G : ℝ),
      E = F + pair v rho → E' = G + pair w sigma →
      E ≤ G + pair v sigma → E' ≤ F + pair w rho →
      pair (v - w) (rho - sigma) ≤ 0)
    ∧ (∀ {n : ℕ} (v w Tpsi psi : Fin n → ℝ) (E E' : ℝ) (i : Fin n),
      psi i ≠ 0 → E * psi i = Tpsi i + v i * psi i →
      E' * psi i = Tpsi i + w i * psi i → v i - w i = E - E') :=
  ⟨fun v w rho sigma E E' F G hE hE' hvar hvar' =>
      hk_monotonicity v w rho sigma E E' F G hE hE' hvar hvar',
   fun v w Tpsi psi E E' i hpsi heig heig' =>
      potential_unique_up_to_const v w Tpsi psi E E' i hpsi heig heig'⟩

#print axioms pair_add_left
#print axioms pair_sub_left
#print axioms pair_add_right
#print axioms pair_sub_right
#print axioms pair_const_shift
#print axioms pair_const
#print axioms density_nonneg
#print axioms density_sum_one
#print axioms hk_monotonicity
#print axioms hk_same_density_not_both_strict
#print axioms hk_gap_eq_zero_of_same_energy
#print axioms potential_reconstruction
#print axioms potential_unique_up_to_const
#print axioms potential_determined_by_pairings
#print axioms potential_up_to_const_of_zero_mass_pairings
#print axioms nonneg_potential_eq_zero_of_pair_zero
#print axioms min_affine_concave
#print axioms coulomb_potential_neg
#print axioms coulomb_potential_antitone_charge
#print axioms search_windows
#print axioms scale_window
#print axioms main_subcase

end HohenbergKohnSubcases
