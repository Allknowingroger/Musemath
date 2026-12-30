import Mathlib.Tactic

/-!
# Šoltés problem subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`soltes-problem-chemical-graphs` (is the 11-cycle the only graph
whose Wiener index is unchanged by deleting any single vertex?
catalogue known: the 11-cycle, with Wiener index 165, is the only
known example of any degree).  Distances are modelled abstractly by
a function `d : V → V → ℕ`; the transmission of a vertex is the sum
of its distances, and twice the Wiener index is the sum of the
transmissions.  Deleting a vertex `v` removes its transmission and
adds a detour excess (the total increase of the remaining pairwise
distances), so the defect is `excess - transmission`.  These are
elementary subcases only: the defect identity, positivity of
transmission, the cycle-versus-path arithmetic showing a cycle can
satisfy the deletion equality only at length 11, the complete
graph never satisfying it, and scale arithmetic.  They do not
classify Šoltés graphs; the posed problem is untouched.
-/

namespace SoltesSubcases

variable {V : Type*} [Fintype V]

/-- Transmission of a vertex: total distance to all vertices. -/
def transmission (d : V → V → ℕ) (v : V) : ℕ := ∑ u, d v u

/-- Twice the Wiener index, as a sum of transmissions. -/
def wiener2 (d : V → V → ℕ) : ℕ := ∑ v, transmission d v

theorem transmission_ge (d : V → V → ℕ) (v u : V) :
    d v u ≤ transmission d v :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

theorem transmission_pos {d : V → V → ℕ} {v u : V} (h : 0 < d v u) :
    0 < transmission d v :=
  lt_of_lt_of_le h (transmission_ge d v u)

theorem wiener2_eq_sum_sum (d : V → V → ℕ) :
    wiener2 d = ∑ v, ∑ u, d v u := rfl

theorem wiener2_comm (d : V → V → ℕ) :
    wiener2 d = ∑ u, ∑ v, d v u := Finset.sum_comm

theorem transmission_le_wiener2 (d : V → V → ℕ) (v : V) :
    transmission d v ≤ wiener2 d :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

/-- If every pair of distinct vertices is at distance at least one,
twice the Wiener index is at least `n * (n - 1)`. -/
theorem wiener2_ge [DecidableEq V] {d : V → V → ℕ}
    (h : ∀ v u : V, v ≠ u → 1 ≤ d v u) :
    Fintype.card V * (Fintype.card V - 1) ≤ wiener2 d := by
  have hterm : ∀ v : V, Fintype.card V - 1 ≤ transmission d v := by
    intro v
    have h1 : ∑ u ∈ Finset.univ \ {v}, 1 ≤ ∑ u ∈ Finset.univ \ {v}, d v u :=
      Finset.sum_le_sum fun u hu => h v u (by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and] at hu
        exact fun hv => hu hv.symm)
    have h2 : ∑ u ∈ Finset.univ \ {v}, d v u ≤ transmission d v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    have hcard : (Finset.univ \ {v}).card = Fintype.card V - 1 := by
      simp [Finset.card_sdiff]
    omega
  calc Fintype.card V * (Fintype.card V - 1)
      = ∑ _v : V, (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ wiener2 d := Finset.sum_le_sum fun v _ => hterm v

/-- The deletion defect: detour excess minus transmission. -/
def defect (transmission excess : ℤ) : ℤ := excess - transmission

theorem defect_eq_zero_iff {t e : ℤ} : defect t e = 0 ↔ e = t := by
  unfold defect; omega

theorem defect_neg_of_excess_zero {t : ℤ} (ht : 0 < t) :
    defect t 0 < 0 := by
  unfold defect; omega

theorem defect_pos_of_excess_gt {t e : ℤ} (h : t < e) :
    0 < defect t e := by
  unfold defect; omega

/-- Detour excess is nonnegative when deletion only lengthens
distances, summed over a finite set of remaining pairs. -/
theorem excess_nonneg {ι : Type*} (s : Finset ι) (d d' : ι → ℤ)
    (h : ∀ i ∈ s, d i ≤ d' i) :
    0 ≤ ∑ i ∈ s, (d' i - d i) :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr (h i hi)

/-- Wiener index of an odd cycle `C_n` (rational formula). -/
def oddCycleW (n : ℚ) : ℚ := n * (n ^ 2 - 1) / 8

/-- Wiener index of an even cycle `C_n` (rational formula). -/
def evenCycleW (n : ℚ) : ℚ := n ^ 3 / 8

/-- Wiener index of a path on `m` vertices (rational formula). -/
def pathW (m : ℚ) : ℚ := (m - 1) * m * (m + 1) / 6

theorem oddCycleW_eleven : oddCycleW 11 = 165 := by
  norm_num [oddCycleW]

theorem pathW_ten : pathW 10 = 165 := by
  norm_num [pathW]

/-- An odd cycle whose Wiener index equals that of the path left by
deleting one vertex has length exactly 11. -/
theorem odd_cycle_eq_path_iff {n : ℚ} (hn : 3 ≤ n) :
    oddCycleW n = pathW (n - 1) ↔ n = 11 := by
  unfold oddCycleW pathW
  constructor
  · intro h
    have h24 : 3 * n * (n ^ 2 - 1) = 4 * ((n - 2) * (n - 1) * n) := by
      linarith
    have hfac : n * (n - 1) * (11 - n) = 0 := by
      nlinarith [h24]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · linarith
  · intro h
    rw [h]; norm_num

/-- An even cycle never has the same Wiener index as the path left
by deleting one vertex (for integer length at least 4). -/
theorem even_cycle_ne_path {n : ℤ} (hn : 4 ≤ n) :
    evenCycleW n ≠ pathW (n - 1) := by
  intro h
  unfold evenCycleW pathW at h
  have h24 : 3 * (n : ℚ) ^ 3 = 4 * ((n - 2) * (n - 1) * n) := by
    linarith
  have hpoly : (n : ℚ) * (n ^ 2 - 12 * n + 8) = 0 := by
    nlinarith [h24]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hquad : (n : ℚ) ^ 2 - 12 * n + 8 = 0 := by
    rcases mul_eq_zero.mp hpoly with h1 | h1
    · exact absurd h1 hnq
    · exact h1
  have hsq : ((n : ℚ) - 6) ^ 2 = 28 := by nlinarith [hquad]
  have hbound : |(n : ℚ) - 6| ≤ 5 ∨ 6 ≤ |(n : ℚ) - 6| := by
    by_cases h1 : |(n : ℚ) - 6| ≤ 5
    · exact Or.inl h1
    · right
      have h1 : (5 : ℚ) < |(n : ℚ) - 6| := lt_of_not_ge h1
      have h2 : |(n : ℚ) - 6| = |((n - 6 : ℤ) : ℚ)| := by push_cast; ring_nf
      rw [h2]
      have h3 : (5 : ℚ) < |((n - 6 : ℤ) : ℚ)| := by rwa [← h2]
      have h4 : 5 < |n - 6| := by exact_mod_cast h3
      have h5 : 6 ≤ |n - 6| := by omega
      exact_mod_cast h5
  rcases hbound with h1 | h1
  · have h2 : ((n : ℚ) - 6) ^ 2 ≤ 25 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h3
    linarith
  · have h2 : (36 : ℚ) ≤ ((n : ℚ) - 6) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 6) h1 2
      rwa [sq_abs] at h3
    linarith

/-- Wiener index of a complete graph (rational formula). -/
def completeW (n : ℚ) : ℚ := n * (n - 1) / 2

theorem complete_deletion_drop {n : ℚ} (hn : 2 ≤ n) :
    completeW n - completeW (n - 1) = n - 1 ∧ 0 < n - 1 := by
  unfold completeW
  constructor <;> linarith

theorem complete_ne_deletion {n : ℚ} (hn : 2 ≤ n) :
    completeW (n - 1) ≠ completeW n := by
  have h := (complete_deletion_drop hn).1
  have hpos := (complete_deletion_drop hn).2
  intro heq
  rw [← heq] at h
  linarith

/-- Vertex-transitive shadow: equal transmissions `c` on `n`
vertices give twice the Wiener index `n * c`. -/
theorem wiener2_of_const_transmission {d : V → V → ℕ} {c : ℕ}
    (h : ∀ v, transmission d v = c) :
    wiener2 d = Fintype.card V * c := by
  unfold wiener2
  rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

theorem scale_window : (11 : ℕ) * 10 / 2 = 55 ∧ 165 = 11 * 15 ∧
    2 * 165 = 11 * 30 := by norm_num

theorem main_subcase :
    oddCycleW 11 = 165 ∧ pathW 10 = 165 ∧
    (∀ n : ℚ, 3 ≤ n → (oddCycleW n = pathW (n - 1) ↔ n = 11)) ∧
    (∀ t e : ℤ, defect t e = 0 ↔ e = t) :=
  ⟨oddCycleW_eleven, pathW_ten, fun _n hn => odd_cycle_eq_path_iff hn,
    fun _t _e => defect_eq_zero_iff⟩

end SoltesSubcases

#print axioms SoltesSubcases.transmission_ge
#print axioms SoltesSubcases.transmission_pos
#print axioms SoltesSubcases.wiener2_comm
#print axioms SoltesSubcases.transmission_le_wiener2
#print axioms SoltesSubcases.wiener2_ge
#print axioms SoltesSubcases.defect_eq_zero_iff
#print axioms SoltesSubcases.defect_neg_of_excess_zero
#print axioms SoltesSubcases.defect_pos_of_excess_gt
#print axioms SoltesSubcases.excess_nonneg
#print axioms SoltesSubcases.oddCycleW_eleven
#print axioms SoltesSubcases.pathW_ten
#print axioms SoltesSubcases.odd_cycle_eq_path_iff
#print axioms SoltesSubcases.even_cycle_ne_path
#print axioms SoltesSubcases.complete_deletion_drop
#print axioms SoltesSubcases.complete_ne_deletion
#print axioms SoltesSubcases.wiener2_of_const_transmission
#print axioms SoltesSubcases.scale_window
#print axioms SoltesSubcases.main_subcase
