import Mathlib.Tactic

/-!
# Heisenberg spin ring subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`heisenberg-spin-rings-odd-k-rule`.  These are elementary subcases only:
configuration magnetisation, parity, bond-diagonal energies, the exact
two-spin singlet/triplet eigenvalues, and momentum-index arithmetic.
They do not prove the posed odd-`k` rule for ground states of
Heisenberg spin rings.
-/

namespace HeisenbergRingSubcases

/-- Spin value of a site: `+1` for up, `-1` for down (twice `Sᶻ`). -/
def spinVal (b : Bool) : ℤ := if b then 1 else -1

theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

theorem spinVal_abs (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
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

/-- On an odd ring the magnetisation can never vanish: the elementary
shadow of the odd-ring ground-state spin. -/
theorem sz2_ne_zero_of_odd {n : ℕ} (hn : Odd n) (c : Fin n → Bool) :
    sz2 c ≠ 0 := by
  intro h
  have := sz2_mod_two c
  rw [h] at this
  obtain ⟨k, hk⟩ := hn
  omega

/-- Flipping two opposite spins preserves magnetisation (the flip term
of the Heisenberg interaction stays inside an `Sz` sector). -/
theorem sz2_flip_pair {n : ℕ} (c : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (hopp : c j = !(c i)) :
    sz2 (Function.update (Function.update c i (c j)) j (c i)) = sz2 c := by
  unfold sz2
  have hfun : Function.update (Function.update c i (c j)) j (c i)
      = c ∘ Equiv.swap i j := by
    funext x
    by_cases hxj : x = j
    · subst hxj; simp [Equiv.swap_apply_right]
    · by_cases hxi : x = i
      · subst hxi; simp [Function.update, hij, Equiv.swap_apply_left]
      · simp [Function.update, hxj, hxi,
          Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [hfun]
  exact Equiv.sum_comp (Equiv.swap i j) (fun x => spinVal (c x))

/-- Diagonal (`SᶻSᶻ`) bond energy, in units where the coupling is one. -/
def bondDiag (a b : Bool) : ℚ := (spinVal a * spinVal b : ℚ) / 4

theorem bondDiag_aligned (b : Bool) : bondDiag b b = 1 / 4 := by
  cases b <;> simp [bondDiag, spinVal]

theorem bondDiag_anti (b : Bool) : bondDiag b (!b) = -1 / 4 := by
  cases b <;> simp [bondDiag, spinVal]

theorem bondDiag_abs (a b : Bool) : |bondDiag a b| = 1 / 4 := by
  cases a <;> cases b <;> simp [bondDiag, spinVal] <;> norm_num

/-- Total diagonal energy of a ring configuration: one bond per site. -/
def diagEnergy {n : ℕ} [NeZero n] (c : Fin n → Bool) : ℚ :=
  ∑ i, bondDiag (c i) (c (i + 1))

theorem diagEnergy_ferro {n : ℕ} [NeZero n] (b : Bool) :
    diagEnergy (fun _ : Fin n => b) = n / 4 := by
  unfold diagEnergy
  simp [bondDiag_aligned]; ring

theorem diagEnergy_abs_le {n : ℕ} [NeZero n] (c : Fin n → Bool) :
    |diagEnergy c| ≤ n / 4 := by
  unfold diagEnergy
  calc |∑ i, bondDiag (c i) (c (i + 1))|
      ≤ ∑ i, |bondDiag (c i) (c (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ = n / 4 := by simp [bondDiag_abs]; ring

/-- Two-spin Heisenberg action on wavefunctions `Bool × Bool → ℚ`:
`H = S₁·S₂`, diagonal `±1/4` plus the flip term `1/2` on antialigned
configurations. -/
def dimerH (ψ : Bool × Bool → ℚ) : Bool × Bool → ℚ := fun p =>
  bondDiag p.1 p.2 * ψ p +
    (if p.1 = p.2 then 0 else (1 / 2) * ψ (p.2, p.1))

/-- The singlet wavefunction. -/
def singlet : Bool × Bool → ℚ := fun p =>
  if p = (true, false) then 1 else if p = (false, true) then -1 else 0

/-- The `m = 0` triplet wavefunction. -/
def triplet : Bool × Bool → ℚ := fun p =>
  if p = (true, false) then 1 else if p = (false, true) then 1 else 0

theorem dimerH_singlet : dimerH singlet = fun p => (-3 / 4) * singlet p := by
  funext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [dimerH, singlet, bondDiag, spinVal] <;> norm_num

theorem dimerH_triplet : dimerH triplet = fun p => (1 / 4) * triplet p := by
  funext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [dimerH, triplet, bondDiag, spinVal] <;> norm_num

theorem singlet_triplet_orthogonal :
    ∑ p : Bool × Bool, singlet p * triplet p = 0 := by
  decide +kernel

theorem singlet_norm_sq : ∑ p : Bool × Bool, singlet p ^ 2 = 2 := by
  decide +kernel

/-- Momentum-index arithmetic shadow: for a ring of `4m + 2` sites the
`k = π` index is `2m + 1`, which is odd; for `4m` sites the `k = 0`
index is even.  This records the parity pattern only, not the rule. -/
theorem momentum_index_parity (m : ℕ) :
    Odd (2 * m + 1) ∧ Even (0 : ℕ) ∧ (4 * m + 2) / 2 = 2 * m + 1 := by
  refine ⟨⟨m, rfl⟩, ⟨0, rfl⟩, by omega⟩

theorem scale_window (n : ℕ) (_hn : 3 ≤ n) : n < 2 ^ n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  exact h

theorem main_subcase :
    (∀ c : Fin 5 → Bool, sz2 c ≠ 0) ∧
    dimerH singlet = (fun p => (-3 / 4) * singlet p) ∧
    dimerH triplet = (fun p => (1 / 4) * triplet p) ∧
    (∀ m : ℕ, Odd (2 * m + 1)) := by
  refine ⟨fun c => sz2_ne_zero_of_odd ⟨2, rfl⟩ c, dimerH_singlet,
    dimerH_triplet, fun m => ⟨m, rfl⟩⟩

#print axioms sz2_abs_le
#print axioms sz2_mod_two
#print axioms sz2_ne_zero_of_odd
#print axioms sz2_flip_pair
#print axioms bondDiag_aligned
#print axioms bondDiag_anti
#print axioms diagEnergy_ferro
#print axioms diagEnergy_abs_le
#print axioms dimerH_singlet
#print axioms dimerH_triplet
#print axioms singlet_triplet_orthogonal
#print axioms singlet_norm_sq
#print axioms momentum_index_parity
#print axioms scale_window
#print axioms main_subcase

end HeisenbergRingSubcases
