import Mathlib.Tactic

/-!
# Even Heisenberg spin rings, first excited triplet: subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`even-heisenberg-spin-rings-first-excited-triplet`.  These are
elementary subcases only: magnetisation (`Sz`) sectors of an even
ring, exact sector dimensions for small rings, the diagonal part of
the ring Hamiltonian in the computational basis, the exact two-spin
singlet/triplet eigenvalues, a one-magnon dispersion shadow, and
abstract degeneracy counting for a triplet level.  They do not prove
that the first excited state of every even antiferromagnetic spin
ring is a single triplet (catalogue known: the ground state is a
nondegenerate singlet, and the lowest level of spin 1 is a single
triplet below all levels of spin 2 or more, by Lieb--Mattis;
diagonalisation finds the triplet as first excited level for small
even rings).
-/

namespace EvenHeisSubcases

open Finset

/-- Twice the magnetisation of a computational-basis configuration. -/
def sz2 {n : ℕ} (s : Fin n → Bool) : ℤ :=
  ∑ i, if s i then 1 else -1

theorem abs_sz2_le {n : ℕ} (s : Fin n → Bool) : |sz2 s| ≤ n := by
  unfold sz2
  calc |∑ i, (if s i then (1 : ℤ) else -1)|
      ≤ ∑ i, |(if s i then (1 : ℤ) else -1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro i _
          cases s i <;> simp
    _ = n := by simp

/-- Flipping every spin negates the magnetisation: the `Sz` and `-Sz`
sectors are in bijection, so a triplet's `m = 1` and `m = -1`
components live in sectors of equal size. -/
theorem sz2_neg {n : ℕ} (s : Fin n → Bool) :
    sz2 (fun i => !(s i)) = -sz2 s := by
  unfold sz2
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [h]

/-- The ferromagnetic configuration has maximal magnetisation. -/
theorem sz2_all_true {n : ℕ} : sz2 (fun _ : Fin n => true) = n := by
  simp [sz2]

theorem sz2_all_false {n : ℕ} : sz2 (fun _ : Fin n => false) = -n := by
  simp [sz2]

/-- Total number of computational-basis configurations. -/
theorem card_configs (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Exact `Sz = 0` sector dimensions `C(2m, m)` for small even rings. -/
theorem sector_dims_zero :
    Nat.choose 4 2 = 6 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 8 4 = 70 ∧
    Nat.choose 10 5 = 252 ∧ Nat.choose 12 6 = 924 ∧
    Nat.choose 14 7 = 3432 := by decide

/-- Exact `Sz = 1` sector dimensions `C(2m, m + 1)`: strictly smaller
than the `Sz = 0` sector, where the triplet's `m = 0` component sits. -/
theorem sector_dims_one :
    Nat.choose 4 3 = 4 ∧ Nat.choose 6 4 = 15 ∧ Nat.choose 8 5 = 56 ∧
    Nat.choose 10 6 = 210 ∧ Nat.choose 12 7 = 792 ∧
    Nat.choose 14 8 = 3003 := by decide

/-- Particle--hole symmetry of sector dimensions. -/
theorem sector_symm {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) (m - 1) = Nat.choose (2 * m) (m + 1) := by
  have h : 2 * m - (m - 1) = m + 1 := by omega
  rw [← h, Nat.choose_symm (by omega)]

/-- Diagonal part of one Heisenberg bond `S_i · S_j` in the
computational basis. -/
def bondDiag (a b : Bool) : ℚ := if a = b then 1 / 4 else -1 / 4

theorem bondDiag_same (a : Bool) : bondDiag a a = 1 / 4 := by
  simp [bondDiag]

theorem bondDiag_diff {a b : Bool} (h : a ≠ b) : bondDiag a b = -1 / 4 := by
  simp [bondDiag, h]

theorem abs_bondDiag (a b : Bool) : |bondDiag a b| = 1 / 4 := by
  unfold bondDiag
  split <;> norm_num

/-- Diagonal energy of a ring configuration (cyclic bonds). -/
def diagEnergy {n : ℕ} [NeZero n] (s : Fin n → Bool) : ℚ :=
  ∑ i, bondDiag (s i) (s (i + 1))

theorem abs_diagEnergy_le {n : ℕ} [NeZero n] (s : Fin n → Bool) :
    |diagEnergy s| ≤ n / 4 := by
  unfold diagEnergy
  calc |∑ i, bondDiag (s i) (s (i + 1))|
      ≤ ∑ i, |bondDiag (s i) (s (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 / 4 : ℚ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact abs_bondDiag _ _
    _ = n / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- The ferromagnetic configuration attains the diagonal bound. -/
theorem diagEnergy_all_true {n : ℕ} [NeZero n] :
    diagEnergy (fun _ : Fin n => true) = n / 4 := by
  unfold diagEnergy
  simp [bondDiag_same, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Two-spin Heisenberg Hamiltonian `S_1 · S_2` acting on
`Fin 4 → ℚ` in the basis `↑↑, ↑↓, ↓↑, ↓↓`. -/
def twoSpinH (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![v 0 / 4, -v 1 / 4 + v 2 / 2, v 1 / 2 - v 2 / 4, v 3 / 4]

def singlet : Fin 4 → ℚ := ![0, 1, -1, 0]
def tripletP : Fin 4 → ℚ := ![1, 0, 0, 0]
def triplet0 : Fin 4 → ℚ := ![0, 1, 1, 0]
def tripletM : Fin 4 → ℚ := ![0, 0, 0, 1]

theorem singlet_eigen : twoSpinH singlet = (-3 / 4 : ℚ) • singlet := by
  funext i
  fin_cases i <;> simp [twoSpinH, singlet] <;> norm_num

theorem tripletP_eigen : twoSpinH tripletP = (1 / 4 : ℚ) • tripletP := by
  funext i
  fin_cases i <;> simp [twoSpinH, tripletP]

theorem triplet0_eigen : twoSpinH triplet0 = (1 / 4 : ℚ) • triplet0 := by
  funext i
  fin_cases i <;> simp [twoSpinH, triplet0] <;> norm_num

theorem tripletM_eigen : twoSpinH tripletM = (1 / 4 : ℚ) • tripletM := by
  funext i
  fin_cases i <;> simp [twoSpinH, tripletM]

/-- Singlet--triplet gap of one bond is exactly one. -/
theorem singlet_triplet_gap : (1 / 4 : ℚ) - (-3 / 4) = 1 := by norm_num

/-- Singlet and `m = 0` triplet are orthogonal. -/
theorem singlet_triplet0_orth :
    ∑ i, singlet i * triplet0 i = 0 := by
  simp [Fin.sum_univ_four, singlet, triplet0]

/-- One-magnon dispersion shadow: energy of a single flipped spin of
momentum `θ` above the ferromagnetic state of an `n`-ring. -/
noncomputable def magnonEnergy (n : ℕ) (θ : ℝ) : ℝ := n / 4 - 1 + Real.cos θ

theorem magnonEnergy_le (n : ℕ) (θ : ℝ) : magnonEnergy n θ ≤ n / 4 := by
  unfold magnonEnergy
  have h := Real.cos_le_one θ
  linarith

theorem magnonEnergy_ge (n : ℕ) (θ : ℝ) : n / 4 - 2 ≤ magnonEnergy n θ := by
  unfold magnonEnergy
  have h := Real.neg_one_le_cos θ
  linarith

theorem magnonEnergy_pi (n : ℕ) : magnonEnergy n Real.pi = n / 4 - 2 := by
  simp [magnonEnergy]
  ring

/-- Abstract degeneracy counting: three distinct indices at one
energy level force that level to have degeneracy at least three, as
a triplet level does. -/
theorem triplet_degeneracy {m : ℕ} (E : Fin m → ℝ) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e : ℝ} (ha : E a = e) (hb : E b = e) (hc : E c = e) :
    3 ≤ (Finset.univ.filter (fun i => E i = e)).card := by
  have hsub : ({a, b, c} : Finset (Fin m)) ⊆
      Finset.univ.filter (fun i => E i = e) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- A ground level attained at exactly one index is nondegenerate,
and any other level lies strictly above it. -/
theorem unique_ground_lt {m : ℕ} (E : Fin m → ℝ) {g i : Fin m}
    (hmin : ∀ j, E g ≤ E j) (hne : i ≠ g)
    (huniq : ∀ j, E j = E g → j = g) : E g < E i := by
  rcases eq_or_lt_of_le (hmin i) with h | h
  · exact absurd (huniq i h.symm) hne
  · exact h

theorem scale_window {m : ℕ} (hm : 2 ≤ m) :
    (0 : ℝ) < 1 / m ∧ 1 / (m : ℝ) ≤ 1 / 2 := by
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hm

theorem main_subcase :
    (∀ {n : ℕ} (s : Fin n → Bool), |sz2 s| ≤ n) ∧
    twoSpinH singlet = (-3 / 4 : ℚ) • singlet ∧
    twoSpinH triplet0 = (1 / 4 : ℚ) • triplet0 ∧
    (∀ n : ℕ, magnonEnergy n Real.pi = n / 4 - 2) := by
  exact ⟨fun s => abs_sz2_le s, singlet_eigen, triplet0_eigen,
    fun n => magnonEnergy_pi n⟩

#print axioms abs_sz2_le
#print axioms sz2_neg
#print axioms sz2_all_true
#print axioms card_configs
#print axioms sector_dims_zero
#print axioms sector_dims_one
#print axioms sector_symm
#print axioms abs_diagEnergy_le
#print axioms diagEnergy_all_true
#print axioms singlet_eigen
#print axioms tripletP_eigen
#print axioms triplet0_eigen
#print axioms tripletM_eigen
#print axioms singlet_triplet_gap
#print axioms singlet_triplet0_orth
#print axioms magnonEnergy_le
#print axioms magnonEnergy_ge
#print axioms magnonEnergy_pi
#print axioms triplet_degeneracy
#print axioms unique_ground_lt
#print axioms scale_window
#print axioms main_subcase

end EvenHeisSubcases
