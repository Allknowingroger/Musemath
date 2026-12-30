import Mathlib.Tactic

/-!
# Ionisation energy versus electron affinity subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`ionization-energy-exceeds-electron-affinity`.  These are elementary
subcases only: the equivalence with strict convexity of the ground-state
energy in the electron number, model energies (quadratic repulsion and a
screened variational shadow), a hydrogenic/variational one-electron
bound, and charge-transfer arithmetic.  They do not prove the posed
inequality for real atoms.
-/

namespace IonizationAffinitySubcases

/-- Ionisation energy at electron number `n ≥ 1`: `E (n-1) - E n`. -/
def ie (E : ℕ → ℝ) (n : ℕ) : ℝ := E (n - 1) - E n

/-- Electron affinity at electron number `n`: `E n - E (n+1)`. -/
def ea (E : ℕ → ℝ) (n : ℕ) : ℝ := E n - E (n + 1)

theorem ie_sub_ea (E : ℕ → ℝ) (n : ℕ) :
    ie E n - ea E n = E (n - 1) + E (n + 1) - 2 * E n := by
  simp [ie, ea]; ring

/-- The posed inequality at `n` is exactly strict convexity of `E` at `n`. -/
theorem ea_lt_ie_iff (E : ℕ → ℝ) (n : ℕ) :
    ea E n < ie E n ↔ 2 * E n < E (n - 1) + E (n + 1) := by
  simp only [ie, ea]; constructor <;> intro h <;> linarith

theorem ea_le_ie_iff (E : ℕ → ℝ) (n : ℕ) :
    ea E n ≤ ie E n ↔ 2 * E n ≤ E (n - 1) + E (n + 1) := by
  simp only [ie, ea]; constructor <;> intro h <;> linarith

/-- Successive ionisation energies telescope to the total binding energy. -/
theorem sum_ie (E : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ie E (k + 1) = E 0 - E n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [ie]

/-- If the affinity is nonpositive and the ionisation energy positive
(the noble-gas shadow), the inequality is immediate. -/
theorem ea_lt_ie_of_nonpos_of_pos {E : ℕ → ℝ} {n : ℕ}
    (h1 : ea E n ≤ 0) (h2 : 0 < ie E n) : ea E n < ie E n :=
  lt_of_le_of_lt h1 h2

/-- Quadratic repulsion model `E n = -a n + b n (n-1) / 2`:
the gap `IE - EA` is exactly the pair repulsion `b`. -/
noncomputable def quadE (a b : ℝ) (n : ℕ) : ℝ := -a * n + b * n * (n - 1) / 2

theorem quad_ie_sub_ea (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ie (quadE a b) n - ea (quadE a b) n = b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [ie, ea, quadE]
  ring

theorem quad_ea_lt_ie (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (hb : 0 < b) :
    ea (quadE a b) n < ie (quadE a b) n := by
  have h := quad_ie_sub_ea a b n hn
  linarith

/-- Screened variational shadow `E n = -(n/2) (Z - s (n-1))²`. -/
noncomputable def screenedE (Z s : ℝ) (n : ℕ) : ℝ := -(n / 2) * (Z - s * (n - 1)) ^ 2

theorem screened_ie_sub_ea (Z s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ie (screenedE Z s) n - ea (screenedE Z s) n
      = s * (2 * Z + 2 * s - 3 * s * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [ie, ea, screenedE]
  ring

/-- In the screened shadow the inequality holds exactly below an
explicit electron-number threshold (for positive screening). -/
theorem screened_ea_lt_ie (Z s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : 0 < s)
    (h : 3 * s * n < 2 * Z + 2 * s) :
    ea (screenedE Z s) n < ie (screenedE Z s) n := by
  have hgap := screened_ie_sub_ea Z s n hn
  have : 0 < s * (2 * Z + 2 * s - 3 * s * n) := by
    apply mul_pos hs
    linarith
  linarith

/-- Hydrogenic one-electron ionisation energy `Z²/2` beats the
screened two-electron model affinity `Z²/2 - 5Z/8 + 25/256` once
`Z > 5/32`: if `E 0 = 0`, `E 1 = -Z²/2` and `E 2 = -(Z - 5/16)²`
(the screened model value, not a variational bound), then
`EA < IE` at `n = 1`. -/
theorem hydrogenic_ea_lt_ie {E : ℕ → ℝ} {Z : ℝ} (hZ : 5 / 32 < Z)
    (h0 : E 0 = 0) (h1 : E 1 = -Z ^ 2 / 2) (h2 : E 2 = -(Z - 5 / 16) ^ 2) :
    ea E 1 < ie E 1 := by
  simp only [ie, ea]
  rw [h0, h1]
  have hexp : (Z - 5 / 16) ^ 2 = Z ^ 2 - 5 * Z / 8 + 25 / 256 := by ring
  rw [hexp] at h2
  norm_num
  linarith [h2, hZ]

/-- Charge transfer `A + B → A⁺ + B⁻` costs `IE A - EA B`; a uniform
bound `EA B ≤ c < IE A` makes every such transfer endothermic. -/
theorem charge_transfer_pos {ieA eaB c : ℝ} (h1 : eaB ≤ c) (h2 : c < ieA) :
    0 < ieA - eaB := by linarith

/-- Cross-species version: if every affinity is at most `c` and every
ionisation energy exceeds `c`, all distant charge transfers cost energy. -/
theorem charge_transfer_pos_of_forall {ι : Type*} (IE EA : ι → ℝ) (c : ℝ)
    (hEA : ∀ i, EA i ≤ c) (hIE : ∀ i, c < IE i) (i j : ι) :
    0 < IE i - EA j :=
  charge_transfer_pos (hEA j) (hIE i)

/-- Affinity is the ionisation energy of the anion: `EA` at `n` is
`IE` at `n + 1` of the same energy sequence. -/
theorem ea_eq_ie_succ (E : ℕ → ℝ) (n : ℕ) : ea E n = ie E (n + 1) := by
  simp [ie, ea]

/-- Hence the posed inequality at every `n ≥ 1` is exactly that
successive ionisation energies strictly grow. -/
theorem ea_lt_ie_iff_ie_grows (E : ℕ → ℝ) (n : ℕ) :
    ea E n < ie E n ↔ ie E (n + 1) < ie E n := by
  rw [ea_eq_ie_succ]

theorem scale_window (n : ℕ) : n < 2 ^ n :=
  Nat.lt_two_pow_self

theorem main_subcase :
    (∀ (E : ℕ → ℝ) (n : ℕ), ea E n < ie E n ↔ 2 * E n < E (n - 1) + E (n + 1))
    ∧ (∀ a b : ℝ, ∀ n : ℕ, 1 ≤ n → 0 < b → ea (quadE a b) n < ie (quadE a b) n)
    ∧ (∀ (E : ℕ → ℝ) (n : ℕ), ea E n = ie E (n + 1)) :=
  ⟨fun E n => ea_lt_ie_iff E n, fun a b n hn hb => quad_ea_lt_ie a b n hn hb,
   fun E n => ea_eq_ie_succ E n⟩

#print axioms ie_sub_ea
#print axioms ea_lt_ie_iff
#print axioms ea_le_ie_iff
#print axioms sum_ie
#print axioms ea_lt_ie_of_nonpos_of_pos
#print axioms quad_ie_sub_ea
#print axioms quad_ea_lt_ie
#print axioms screened_ie_sub_ea
#print axioms screened_ea_lt_ie
#print axioms hydrogenic_ea_lt_ie
#print axioms charge_transfer_pos
#print axioms charge_transfer_pos_of_forall
#print axioms ea_eq_ie_succ
#print axioms ea_lt_ie_iff_ie_grows
#print axioms scale_window
#print axioms main_subcase

end IonizationAffinitySubcases
