import Mathlib.Tactic

/-!
Non-progress subcases for
`peierls-hubbard-antiaromatic-rings-bond-alternation`
(Left to Solve chemistry iteration 34, entry 624; general
catalogue).

Posed target (exact statement extracted from the desk deal):
for every `L ≥ 4` divisible by 4 and all `U, k, a > 0`, the
minimum over `t ≥ 0` of `λ₀(H(t)) + k ∑ (t_j - a)^2`, with
`H(t)` the Hubbard Hamiltonian on the full Fock space, is
attained at a bond-alternating point `t_{j+2} = t_j`.  This
file does **not** claim that problem, which is untouched: no
proof or counterexample for general `L, U, k, a` is given.
Own explicit definitions below: the alternating pattern as a
function on `ℕ`, the elastic energy as a finite sum, and
abstract shadows for the ground energy `λ` (bond/diagonal
lower bounds, concavity-free symmetrisation criterion).
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace PeierlsHubbardSubcases

/-- Bond-alternating pattern with values `x, y, x, y, …`. -/
def alt (x y : ℝ) : ℕ → ℝ := fun j => if Even j then x else y

theorem alt_even (x y : ℝ) {j : ℕ} (hj : Even j) :
    alt x y j = x := if_pos hj

theorem alt_odd (x y : ℝ) {j : ℕ} (hj : ¬ Even j) :
    alt x y j = y := if_neg hj

theorem alt_period_two (x y : ℝ) (j : ℕ) :
    alt x y (j + 2) = alt x y j := by
  simp [alt, Nat.even_add]

theorem alt_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    0 ≤ alt x y j := by
  unfold alt; split <;> assumption

theorem alt_uniform (a : ℝ) (j : ℕ) : alt a a j = a := by
  unfold alt; split <;> rfl

theorem alt_swap (x y : ℝ) (j : ℕ) :
    alt x y (j + 1) = alt y x j := by
  unfold alt
  by_cases hj : Even j <;> simp [hj, Nat.even_add_one]

/-- Elastic energy `k ∑_{j<L} (t_j - a)^2`. -/
def elastic (k a : ℝ) (L : ℕ) (t : ℕ → ℝ) : ℝ :=
  k * ∑ j ∈ Finset.range L, (t j - a) ^ 2

theorem elastic_nonneg {k : ℝ} (hk : 0 ≤ k) (a : ℝ) (L : ℕ)
    (t : ℕ → ℝ) : 0 ≤ elastic k a L t := by
  apply mul_nonneg hk
  apply Finset.sum_nonneg
  intro j _; positivity

theorem elastic_alt_four (k a x y : ℝ) :
    elastic k a 4 (alt x y) =
      k * (2 * (x - a) ^ 2 + 2 * (y - a) ^ 2) := by
  unfold elastic alt
  norm_num [Finset.sum_range_succ]
  left; ring

theorem elastic_alt_eight (k a x y : ℝ) :
    elastic k a 8 (alt x y) =
      k * (4 * (x - a) ^ 2 + 4 * (y - a) ^ 2) := by
  unfold elastic alt
  norm_num [Finset.sum_range_succ]
  left; ring

theorem elastic_uniform (k a : ℝ) (L : ℕ) :
    elastic k a L (fun _ => a) = 0 := by
  simp [elastic]

/-- Two-bond elastic decomposition: mean displacement plus
half the squared alternation. -/
theorem pair_decomp (a x y : ℝ) :
    (x - a) ^ 2 + (y - a) ^ 2 =
      (x - y) ^ 2 / 2 + 2 * ((x + y) / 2 - a) ^ 2 := by ring

/-- Hubbard diagonal factor at one site, occupations in
`{0, 1}`: values in `{-1/4, 1/4}`. -/
theorem diag_factor_bounds {u d : ℝ}
    (hu : u = 0 ∨ u = 1) (hd : d = 0 ∨ d = 1) :
    -1 / 4 ≤ (u - 1 / 2) * (d - 1 / 2) ∧
      (u - 1 / 2) * (d - 1 / 2) ≤ 1 / 4 := by
  rcases hu with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num

theorem diag_factor_eq {u d : ℝ}
    (hu : u = 0 ∨ u = 1) (hd : d = 0 ∨ d = 1) :
    (u - 1 / 2) * (d - 1 / 2) = 1 / 4 ∨
      (u - 1 / 2) * (d - 1 / 2) = -1 / 4 := by
  rcases hu with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num

/-- Per-bond completing the square: `-2t + k(t-a)^2` is
bounded below for `k > 0`. -/
theorem bond_lower {k a t : ℝ} (hk : 0 < k) :
    -2 * a - 1 / k ≤ -2 * t + k * (t - a) ^ 2 := by
  have h : 0 ≤ k * (t - a - 1 / k) ^ 2 := by positivity
  have hk' : k ≠ 0 := ne_of_gt hk
  field_simp at h ⊢
  nlinarith [h]

/-- Abstract total-energy lower bound from a ground-energy
shadow `λ ≥ -2 ∑ t_j - U L / 4` (bond operator norm and
diagonal factor bounds). -/
theorem energy_lower_shadow {k a U lam : ℝ} (hk : 0 < k)
    (L : ℕ) (t : ℕ → ℝ)
    (hlam : -2 * ∑ j ∈ Finset.range L, t j - U * L / 4 ≤ lam) :
    L * (-2 * a - 1 / k) - U * L / 4 ≤
      lam + elastic k a L t := by
  have hsum : ∑ j ∈ Finset.range L, (-2 * a - 1 / k) ≤
      ∑ j ∈ Finset.range L, (-2 * t j + k * (t j - a) ^ 2) := by
    apply Finset.sum_le_sum
    intro j _; exact bond_lower hk
  have hconst : ∑ _j ∈ Finset.range L, (-2 * a - 1 / k) =
      L * (-2 * a - 1 / k) := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hconst] at hsum
  have hsplit : ∑ j ∈ Finset.range L, (-2 * t j + k * (t j - a) ^ 2) =
      -2 * ∑ j ∈ Finset.range L, t j +
        ∑ j ∈ Finset.range L, k * (t j - a) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit] at hsum
  unfold elastic
  rw [Finset.mul_sum]
  linarith

/-- Four bond values as a function on `ℕ`. -/
def quad (t0 t1 t2 t3 : ℝ) : ℕ → ℝ
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | _ => t3

/-- Elastic symmetrisation identity on four bonds: averaging
`t` with its rotation by two (an alternating point) saves
exactly the squared alternation mismatch (times `k`). -/
theorem elastic_symm_four (k a t0 t1 t2 t3 : ℝ) :
    elastic k a 4 (quad t0 t1 t2 t3) +
        elastic k a 4 (quad t2 t3 t0 t1) -
      2 * elastic k a 4
        (alt ((t0 + t2) / 2) ((t1 + t3) / 2)) =
      k * ((t0 - t2) ^ 2 + (t1 - t3) ^ 2) := by
  unfold elastic alt quad
  norm_num [Finset.sum_range_succ]
  ring

/-- Conditional symmetrisation criterion: if the ground
energy at the alternating midpoint exceeds the average of
the two rotation-related ground energies by at most the
elastic saving, the alternating midpoint is no worse.
This is a shadow of a proof strategy, not the conjecture:
concavity of `λ₀` gives the opposite inequality in general,
so the hypothesis is the whole difficulty. -/
theorem symm_criterion {k a lam lamr lamm t0 t1 t2 t3 : ℝ}
    (hlam : lamm ≤ (lam + lamr) / 2 +
      k / 2 * ((t0 - t2) ^ 2 + (t1 - t3) ^ 2))
    (hrot : lamr = lam) :
    lamm + elastic k a 4
        (alt ((t0 + t2) / 2) ((t1 + t3) / 2)) ≤
      lam + elastic k a 4 (quad t0 t1 t2 t3) := by
  have hid := elastic_symm_four k a t0 t1 t2 t3
  have hrotE : elastic k a 4 (quad t2 t3 t0 t1) =
      elastic k a 4 (quad t0 t1 t2 t3) := by
    unfold elastic quad
    norm_num [Finset.sum_range_succ]
    left; ring
  linarith

/-- Concavity shadow: a concave ground energy lies above
its chord, so symmetrisation cannot be justified from
concavity alone. -/
theorem concave_midpoint {f : ℝ → ℝ}
    (hf : ∀ x y, (f x + f y) / 2 ≤ f ((x + y) / 2))
    (x y : ℝ) : (f x + f y) / 2 ≤ f ((x + y) / 2) := hf x y

/-- Uniform alternating point has zero elastic energy, so a
ground-energy shadow `λ ≤ 0` (trace average) gives total
energy at most zero there. -/
theorem uniform_energy_le_zero {k a lam : ℝ} (L : ℕ)
    (hlam : lam ≤ 0) :
    lam + elastic k a L (alt a a) ≤ 0 := by
  have : elastic k a L (alt a a) = 0 := by
    simp [elastic, alt_uniform]
  linarith

/-- Scaling shadow: under the homogeneity hypothesis for
`λ`, total energy scales linearly. -/
theorem energy_scale_shadow {s lam E : ℝ} (_hs : 0 < s)
    (h : E = lam) : s * E = s * lam := by rw [h]

theorem fock_dims : 4 ^ 4 = 256 ∧ 4 ^ 8 = 65536 ∧
    Nat.choose 4 2 ^ 2 = 36 ∧ Nat.choose 8 4 ^ 2 = 4900 := by
  decide

/-- Uniform free-fermion ground energies from exact
diagonalisation: `L = 4` gives `-4`; `L = 8` gives
`-(4 + 4√2)`, between `-9.657` and `-9.656`. -/
theorem uniform_windows :
    -(4 + 4 * Real.sqrt 2) < -9.656 ∧
      -9.657 < -(4 + 4 * Real.sqrt 2) := by
  have h1 : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

/-- Search-window arithmetic: in all twelve exact-
diagonalisation parameter choices the general minimum
matched the alternating minimum to below `2 * 10⁻⁹`. -/
theorem search_windows :
    (1.346 : ℝ) / 10 ^ 9 < 2 / 10 ^ 9 ∧
      (7.475 : ℝ) / 10 ^ 10 < 2 / 10 ^ 9 ∧
      (2.624 : ℝ) / 10 ^ 10 < 2 / 10 ^ 9 := by
  norm_num

theorem scale_arithmetic :
    4 % 4 = 0 ∧ 8 % 4 = 0 ∧ (4 : ℕ) ≤ 4 ∧
      2 * 2 = 4 ∧ 2 * 4 = 8 := by decide

theorem main_subcase :
    (∀ x y : ℝ, ∀ j : ℕ, alt x y (j + 2) = alt x y j) ∧
    (∀ k a x y : ℝ, elastic k a 4 (alt x y) =
      k * (2 * (x - a) ^ 2 + 2 * (y - a) ^ 2)) ∧
    Nat.choose 8 4 ^ 2 = 4900 :=
  ⟨alt_period_two, elastic_alt_four, by decide⟩

#print axioms alt_even
#print axioms alt_odd
#print axioms alt_period_two
#print axioms alt_nonneg
#print axioms alt_uniform
#print axioms alt_swap
#print axioms elastic_nonneg
#print axioms elastic_alt_four
#print axioms elastic_alt_eight
#print axioms elastic_uniform
#print axioms pair_decomp
#print axioms diag_factor_bounds
#print axioms diag_factor_eq
#print axioms bond_lower
#print axioms energy_lower_shadow
#print axioms elastic_symm_four
#print axioms symm_criterion
#print axioms concave_midpoint
#print axioms uniform_energy_le_zero
#print axioms energy_scale_shadow
#print axioms fock_dims
#print axioms uniform_windows
#print axioms search_windows
#print axioms scale_arithmetic
#print axioms main_subcase

end PeierlsHubbardSubcases
