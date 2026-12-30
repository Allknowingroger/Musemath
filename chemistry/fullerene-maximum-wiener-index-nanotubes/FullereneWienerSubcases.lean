import Mathlib.Tactic

/-!
# Fullerene maximum Wiener index subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`fullerene-maximum-wiener-index-nanotubes` (which fullerene is the
most stretched out?  The nanotube formula for the largest Wiener
index).  The exact desk statement was not extracted (desk
`steps_paused`, no lease); the catalogue title is the posed target
used here.  This is a File entry whose checker is not ready, so it
cannot be settled on the desk.

A distance shadow `d : Fin n → Fin n → ℕ` stands for graph distance
in a fullerene.  The transmission of `i` is `∑ j, d i j` and
`wiener2` is the ordered-pair Wiener sum `∑ i, transmission i`,
twice the usual Wiener index.  Elementary subcases only:
transmission/Wiener bounds, fullerene Euler arithmetic, nanotube
layer and diameter arithmetic, the parity quasi-polynomial
formulas fitted to the computed (5,5)-nanotube Wiener values in
search (recorded as arithmetic shadows, not proved to count
distances in the tube graph here), the cubic Moore shell sum, the
path-graph Wiener formula for comparison, and search arithmetic.
No maximality over fullerenes is proved and no nanotube formula
for the maximum is established; the posed problem is untouched.
-/

namespace FullereneWienerSubcases

variable {n : ℕ} (d : Fin n → Fin n → ℕ)

/-- Transmission (total distance) of a vertex in the shadow. -/
def transmission (i : Fin n) : ℕ := ∑ j, d i j

/-- Ordered-pair Wiener sum: twice the usual Wiener index. -/
def wiener2 : ℕ := ∑ i, transmission d i

theorem wiener2_eq_double_sum :
    wiener2 d = ∑ i, ∑ j, d i j := rfl

/-- Every other vertex contributes at least one to a transmission. -/
theorem transmission_ge (hd : ∀ i j, i ≠ j → 1 ≤ d i j)
    (i : Fin n) : n - 1 ≤ transmission d i := by
  unfold transmission
  calc n - 1 = ∑ _j ∈ Finset.univ \ {i}, 1 := by
        simp [Finset.card_sdiff]
    _ ≤ ∑ j ∈ Finset.univ \ {i}, d i j :=
        Finset.sum_le_sum fun j hj => by
          simp at hj
          exact hd i j (Ne.symm hj)
    _ ≤ ∑ j, d i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => Nat.zero_le _

/-- A diameter bound bounds every transmission. -/
theorem transmission_le_diameter (D : ℕ)
    (hd : ∀ i j, i ≠ j → d i j ≤ D) (hii : ∀ i, d i i = 0)
    (i : Fin n) : transmission d i ≤ (n - 1) * D := by
  unfold transmission
  calc ∑ j, d i j = ∑ j ∈ Finset.univ \ {i}, d i j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ {i})]
        simp [hii i]
    _ ≤ ∑ _j ∈ Finset.univ \ {i}, D :=
        Finset.sum_le_sum fun j hj => by
          simp at hj
          exact hd i j (Ne.symm hj)
    _ = (n - 1) * D := by
        simp [Finset.card_sdiff, mul_comm]

/-- Lower bound for the ordered Wiener sum. -/
theorem wiener2_ge (hd : ∀ i j, i ≠ j → 1 ≤ d i j) :
    n * (n - 1) ≤ wiener2 d := by
  unfold wiener2
  calc n * (n - 1) = ∑ _i : Fin n, (n - 1) := by simp
    _ ≤ ∑ i, transmission d i :=
        Finset.sum_le_sum fun i _ => transmission_ge d hd i

/-- Diameter upper bound for the ordered Wiener sum. -/
theorem wiener2_le_diameter (D : ℕ)
    (hd : ∀ i j, i ≠ j → d i j ≤ D) (hii : ∀ i, d i i = 0) :
    wiener2 d ≤ n * ((n - 1) * D) := by
  unfold wiener2
  calc ∑ i, transmission d i ≤ ∑ _i : Fin n, ((n - 1) * D) :=
        Finset.sum_le_sum fun i _ =>
          transmission_le_diameter d D hd hii i
    _ = n * ((n - 1) * D) := by simp

/-- The ordered Wiener sum is trapped by uniform transmission
bounds. -/
theorem wiener2_between (a b : ℕ)
    (h : ∀ i, a ≤ transmission d i ∧ transmission d i ≤ b) :
    n * a ≤ wiener2 d ∧ wiener2 d ≤ n * b := by
  constructor
  · unfold wiener2
    calc n * a = ∑ _i : Fin n, a := by simp
      _ ≤ ∑ i, transmission d i :=
          Finset.sum_le_sum fun i _ => (h i).1
  · unfold wiener2
    calc ∑ i, transmission d i ≤ ∑ _i : Fin n, b :=
          Finset.sum_le_sum fun i _ => (h i).2
      _ = n * b := by simp

/-- Fullerene Euler arithmetic forces twelve pentagons: cubic
graph, pentagon/hexagon faces, Euler characteristic two. -/
theorem twelve_pentagons (nv e f p h : ℤ)
    (hcubic : 3 * nv = 2 * e) (hfaces : 5 * p + 6 * h = 2 * e)
    (hcount : p + h = f) (heuler : nv - e + f = 2) : p = 12 := by
  linarith

/-- With twelve pentagons, twice the hexagon count is `n - 20`. -/
theorem hexagon_count (nv e f h : ℤ)
    (hcubic : 3 * nv = 2 * e) (hfaces : 5 * 12 + 6 * h = 2 * e)
    (_hcount : 12 + h = f) (_heuler : nv - e + f = 2) :
    2 * h = nv - 20 := by
  linarith

/-- (5,5)-nanotube layer count: caps `5,5`, then `4 + m` belts of
ten, then caps `5,5`, give `60 + 10m` atoms. -/
theorem nanotube_atom_count (m : ℕ) :
    5 + 5 + 10 * (4 + m) + 5 + 5 = 60 + 10 * m := by ring

/-- Diameter shadow from search: the (5,5) tube with `m` extra
belts has diameter `9 + m`, so `n = 10 * diameter - 30`. -/
theorem nanotube_diameter_shadow (m : ℕ) :
    (60 + 10 * m : ℤ) = 10 * (9 + m) - 30 := by ring

/-- Cubic Moore shell sum: shells of sizes `3, 6, 12, ...` total
`3 * (2 ^ D - 1)` vertices within distance `D` in the shadow. -/
theorem moore_shell_sum (D : ℕ) :
    ∑ k ∈ Finset.range D, 3 * 2 ^ k = 3 * (2 ^ D - 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, ih]
      have h : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have h2 : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
      omega

/-- Path-graph Wiener index formula (comparison): a path is far
more stretched than any cubic fullerene shadow of the same order. -/
def pathWiener (n : ℕ) : ℚ := n * (n ^ 2 - 1) / 6

theorem pathWiener_succ_sub (n : ℕ) :
    pathWiener (n + 1) - pathWiener n = n * (n + 1) / 2 := by
  unfold pathWiener
  push_cast
  ring

theorem pathWiener_values :
    pathWiener 20 = 1330 ∧ pathWiener 60 = 35990 := by
  unfold pathWiener
  norm_num

/-- Odd-parity (5,5)-nanotube Wiener formula fitted in search:
extra belts `m = 2k + 1`.  Arithmetic shadow only. -/
def nanotubeWienerOdd (k : ℕ) : ℚ :=
  12375 + 27020 / 3 * k + 1900 * k ^ 2 + 400 / 3 * k ^ 3

theorem nanotubeWienerOdd_values :
    nanotubeWienerOdd 0 = 12375 ∧ nanotubeWienerOdd 1 = 23415 ∧
    nanotubeWienerOdd 2 = 39055 ∧ nanotubeWienerOdd 6 = 163615 := by
  unfold nanotubeWienerOdd
  norm_num

/-- Even-parity formula fitted in search for extra belts
`m = 2k`, `k ≥ 1` (the `k = 0` C60 endpoint is exceptional). -/
def nanotubeWienerEven (k : ℕ) : ℚ :=
  8300 + 21620 / 3 * k + 1700 * k ^ 2 + 400 / 3 * k ^ 3

theorem nanotubeWienerEven_values :
    nanotubeWienerEven 1 = 17340 ∧ nanotubeWienerEven 2 = 30580 ∧
    nanotubeWienerEven 6 = 141540 ∧ nanotubeWienerEven 13 = 682220 := by
  unfold nanotubeWienerEven
  norm_num

/-- Leading coefficients: the nanotube shadow grows like
`n ^ 3 / 60`, one tenth of the path coefficient `n ^ 3 / 6`. -/
theorem leading_coefficients :
    (1 : ℚ) / 60 < 1 / 6 ∧ (1 : ℚ) / 6 = 10 * (1 / 60) := by
  norm_num

/-- Search comparisons: at C80 the (5,5) tube (17340) is below
the Goldberg fullerene (17600) and below every random sample
(maximum 17500), so it is not maximal there; at C180 the tube
(141540) is above Goldberg (135120), the random maximum
(134870) and the wider (6,6) tube (135816); at C320 the tube
(682220) is above Goldberg (571620). -/
theorem search_comparisons :
    17340 < 17600 ∧ 17340 < 17500 ∧ 135120 < 141540 ∧
    134870 < 141540 ∧ 135816 < 141540 ∧ 571620 < 682220 ∧
    48396 < 48820 ∧ 287916 < 308060 := by
  norm_num

/-- Scale arithmetic: `W / n ^ 3` for the C320 tube lies between
the limiting shadow coefficient `1 / 60` and `21 / 1000`. -/
theorem scale_window :
    (1 : ℚ) / 60 < (682220 : ℚ) / 320 ^ 3 ∧
    (682220 : ℚ) / 320 ^ 3 < 21 / 1000 ∧
    60 + 10 * 26 = 320 ∧ 72 + 12 * 9 = 180 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> norm_num

theorem main_subcase (m : ℕ) :
    5 + 5 + 10 * (4 + m) + 5 + 5 = 60 + 10 * m ∧
    nanotubeWienerOdd 6 = 163615 ∧
    17340 < 17600 ∧ 135120 < 141540 := by
  refine ⟨nanotube_atom_count m, ?_, by norm_num, by norm_num⟩
  unfold nanotubeWienerOdd
  norm_num

#print axioms wiener2_eq_double_sum
#print axioms transmission_ge
#print axioms transmission_le_diameter
#print axioms wiener2_ge
#print axioms wiener2_le_diameter
#print axioms wiener2_between
#print axioms twelve_pentagons
#print axioms hexagon_count
#print axioms nanotube_atom_count
#print axioms nanotube_diameter_shadow
#print axioms moore_shell_sum
#print axioms pathWiener_succ_sub
#print axioms pathWiener_values
#print axioms nanotubeWienerOdd_values
#print axioms nanotubeWienerEven_values
#print axioms leading_coefficients
#print axioms search_comparisons
#print axioms scale_window
#print axioms main_subcase

end FullereneWienerSubcases
