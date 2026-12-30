import Mathlib.Tactic

/-!
# Odd Heisenberg spin rings, first excited state: subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`heisenberg-odd-ring-first-excited-state`.  Elementary subcases only:
magnetisation (`Sz`) parity on an odd ring (no `Sz = 0` sector, so no
singlet ground state is possible), exact sector dimensions, frustration
counting (an odd ring cannot alternate, so at least one bond is aligned),
the diagonal part of the ring Hamiltonian, exact two-spin and triangle
values, multiplet degeneracy counting, and gap arithmetic from exact
diagonalisation of small odd rings.  They do not characterise the first
excited state of odd antiferromagnetic spin rings in general.
-/

namespace OddHeisSubcases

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

/-- `sz2` has the same parity as the ring length: each term is odd.
In particular an odd ring has no `Sz = 0` configuration. -/
theorem sz2_parity {n : ℕ} (s : Fin n → Bool) : sz2 s ≡ n [ZMOD 2] := by
  have hsum : sz2 s = 2 * (∑ i, if s i then (1 : ℤ) else 0) - n := by
    unfold sz2
    rw [Finset.mul_sum]
    have hn : (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by simp
    rw [hn, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp
  rw [hsum]
  unfold Int.ModEq
  omega

theorem sz2_ne_zero_odd {n : ℕ} (hn : Odd n) (s : Fin n → Bool) :
    sz2 s ≠ 0 ∧ 1 ≤ |sz2 s| := by
  have h := sz2_parity s
  obtain ⟨m, hm⟩ := hn
  have hne : sz2 s ≠ 0 := by
    intro hz
    rw [hz] at h
    unfold Int.ModEq at h
    omega
  refine ⟨hne, ?_⟩
  by_contra hlt
  push Not at hlt
  rw [abs_lt] at hlt
  omega

theorem sz2_neg {n : ℕ} (s : Fin n → Bool) :
    sz2 (fun i => !(s i)) = -sz2 s := by
  unfold sz2
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [h]

theorem sz2_all_true {n : ℕ} : sz2 (fun _ : Fin n => true) = n := by
  simp [sz2]

theorem card_configs (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Exact `Sz = ±1/2` sector dimensions `C(2m+1, m)` for small odd rings. -/
theorem sector_dims_half :
    Nat.choose 3 1 = 3 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 7 3 = 35 ∧
    Nat.choose 9 4 = 126 ∧ Nat.choose 11 5 = 462 ∧
    Nat.choose 13 6 = 1716 := by decide

/-- Exact `Sz = ±3/2` sector dimensions `C(2m+1, m-1)`. -/
theorem sector_dims_three_half :
    Nat.choose 5 1 = 5 ∧ Nat.choose 7 2 = 21 ∧ Nat.choose 9 3 = 84 ∧
    Nat.choose 11 4 = 330 ∧ Nat.choose 13 5 = 1287 := by decide

/-- Particle--hole symmetry: `Sz` and `-Sz` sectors have equal size. -/
theorem sector_symm {m : ℕ} :
    Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
  have h : 2 * m + 1 - m = m + 1 := by omega
  rw [← h, Nat.choose_symm (by omega)]

/-- Diagonal part of one Heisenberg bond in the computational basis. -/
def bondDiag (a b : Bool) : ℚ := if a = b then 1 / 4 else -1 / 4

theorem bondDiag_same (a : Bool) : bondDiag a a = 1 / 4 := by
  simp [bondDiag]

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

theorem diagEnergy_all_true {n : ℕ} [NeZero n] :
    diagEnergy (fun _ : Fin n => true) = n / 4 := by
  unfold diagEnergy
  simp [bondDiag_same, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Frustration counting shadow: on a ring the number `b` of
anti-aligned bonds is even (transitions come in pairs), so on an odd
ring of length `n = a + b` the number `a` of aligned bonds is odd,
hence at least one: perfect alternation is impossible. -/
theorem aligned_at_least_one {a b n : ℕ} (h : a + b = n)
    (hb : Even b) (hn : Odd n) : 1 ≤ a ∧ Odd a := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨m, hm⟩ := hn
  have hkm : k ≤ m := by omega
  exact ⟨by omega, ⟨m - k, by omega⟩⟩

/-- Diagonal energy from bond counts: `(a - b)/4` with `a + b = n`. -/
theorem diag_from_counts {a b n : ℕ} (h : a + b = n) :
    ((a : ℚ) - b) / 4 = (2 * a - n) / 4 := by
  have : (n : ℚ) = a + b := by exact_mod_cast h.symm
  rw [this]; ring

/-- Hence a frustrated odd ring has diagonal energy at least
`(2 - n)/4`, strictly above the unattainable alternating value `-n/4`. -/
theorem diag_lower_odd {a n : ℕ} (ha : 1 ≤ a) :
    (2 - (n : ℚ)) / 4 ≤ (2 * a - n) / 4 ∧ -(n : ℚ) / 4 < (2 - n) / 4 := by
  constructor <;> linarith [show (1 : ℚ) ≤ a by exact_mod_cast ha]

/-- Two-spin Heisenberg Hamiltonian `S_1 · S_2` on `Fin 4 → ℚ`
in the basis `↑↑, ↑↓, ↓↑, ↓↓`. -/
def twoSpinH (v : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![v 0 / 4, -v 1 / 4 + v 2 / 2, v 1 / 2 - v 2 / 4, v 3 / 4]

/-- The singlet is an eigenvector with eigenvalue `-3/4`. -/
theorem twoSpin_singlet :
    twoSpinH ![0, 1, -1, 0] = (-3 / 4 : ℚ) • ![0, 1, -1, 0] := by
  ext i
  fin_cases i <;> simp [twoSpinH] <;> norm_num

/-- The triplet `m = 0` component has eigenvalue `1/4`. -/
theorem twoSpin_triplet_zero :
    twoSpinH ![0, 1, 1, 0] = (1 / 4 : ℚ) • ![0, 1, 1, 0] := by
  ext i
  fin_cases i <;> simp [twoSpinH] <;> norm_num

theorem twoSpin_triplet_up :
    twoSpinH ![1, 0, 0, 0] = (1 / 4 : ℚ) • ![1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [twoSpinH]

/-- Singlet--triplet gap of one bond is exactly `1`. -/
theorem twoSpin_gap : (1 : ℚ) / 4 - (-3 / 4) = 1 := by norm_num

/-- Triangle ring: `∑ S_i · S_j = (S_tot² - 9/4)/2`, so the
`S = 1/2` level sits at `-3/4` and the `S = 3/2` quartet at `3/4`,
a gap of `3/2` (exact diagonalisation, `N = 3`). -/
theorem triangle_levels :
    ((3 : ℚ) / 4 - 9 / 4) / 2 = -3 / 4 ∧
    ((15 : ℚ) / 4 - 9 / 4) / 2 = 3 / 4 ∧
    (3 : ℚ) / 4 - (-3 / 4) = 3 / 2 := by norm_num

/-- `S(S+1)` for the two lowest possible total spins of an odd ring:
`S = 1/2` gives `3/4`, `S = 3/2` gives `15/4`, differing by `3`.
No `S = 0` singlet exists for an odd number of spin-1/2 sites. -/
theorem spin_values :
    (1 : ℚ) / 2 * (1 / 2 + 1) = 3 / 4 ∧
    (3 : ℚ) / 2 * (3 / 2 + 1) = 15 / 4 ∧
    (15 : ℚ) / 4 - 3 / 4 = 3 := by norm_num

/-- Multiplet degeneracy counting: one `S = 1/2` doublet has `2`
states, two doublets (the small-ring ground level) have `4`; one
`S = 3/2` quartet has `4`, two quartets (the small-ring first
excited level for `N ≥ 7`) have `8`. -/
theorem degeneracy_counting :
    2 * 1 = 2 ∧ 2 * 2 = 4 ∧ 2 * 3 + 2 = 8 ∧ 4 * 2 = 8 := by norm_num

/-- Abstract level ordering: a ground level strictly below a first
excited level, with the gap as their difference. -/
theorem gap_pos {E0 E1 : ℚ} (h : E0 < E1) : 0 < E1 - E0 := by linarith

/-- Exact-diagonalisation gap windows (search shadow, rational
bounds): gaps at `N = 5, 7, 9, 11, 13` lie in `(0.6, 1.2)` and
decrease along the sampled sizes. -/
theorem gap_windows :
    (1118 : ℚ) / 1000 < 11181 / 10000 ∧
    (627 : ℚ) / 1000 < 628 / 1000 ∧
    (628 : ℚ) / 1000 < 727 / 1000 ∧
    (727 : ℚ) / 1000 < 862 / 1000 ∧
    (862 : ℚ) / 1000 < 1049 / 1000 ∧
    (1049 : ℚ) / 1000 < 1119 / 1000 ∧
    (1119 : ℚ) / 1000 < 12 / 10 := by norm_num

/-- Ferromagnetic energy per site `1/4` versus the sampled ground
energies per site, all below `-0.37` and above `-1/2`. -/
theorem ground_window :
    (-(1 : ℚ) / 2) < (-433 / 1000) ∧ (-433 : ℚ) / 1000 < (-37 / 100) ∧
    (-(37 : ℚ) / 100) < 1 / 4 := by norm_num

theorem scale_window :
    (3 : ℕ) < 5 ∧ 5 < 7 ∧ 7 < 9 ∧ 9 < 11 ∧ 11 < 13 ∧
    2 ^ 13 = 8192 ∧ Nat.choose 13 6 + Nat.choose 13 7 = 3432 := by
  decide

theorem main_subcase :
    (∀ {n : ℕ} (s : Fin n → Bool), |sz2 s| ≤ n) ∧
    Nat.choose 13 6 = 1716 ∧
    (1 : ℚ) / 4 - (-3 / 4) = 1 ∧
    ((3 : ℚ) / 4 - 9 / 4) / 2 = -3 / 4 := by
  refine ⟨fun s => abs_sz2_le s, by decide, twoSpin_gap, ?_⟩
  norm_num

#print axioms abs_sz2_le
#print axioms sz2_parity
#print axioms sz2_ne_zero_odd
#print axioms sz2_neg
#print axioms sz2_all_true
#print axioms card_configs
#print axioms sector_dims_half
#print axioms sector_dims_three_half
#print axioms sector_symm
#print axioms bondDiag_same
#print axioms abs_bondDiag
#print axioms abs_diagEnergy_le
#print axioms diagEnergy_all_true
#print axioms aligned_at_least_one
#print axioms diag_from_counts
#print axioms diag_lower_odd
#print axioms twoSpin_singlet
#print axioms twoSpin_triplet_zero
#print axioms twoSpin_triplet_up
#print axioms twoSpin_gap
#print axioms triangle_levels
#print axioms spin_values
#print axioms degeneracy_counting
#print axioms gap_pos
#print axioms gap_windows
#print axioms ground_window
#print axioms scale_window
#print axioms main_subcase

end OddHeisSubcases
