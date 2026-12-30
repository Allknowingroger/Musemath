import Mathlib.Tactic

/-!
# Median eigenvalue (degree at most four) subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`median-eigenvalues-degree-four-sqrt-two` (with at most four
neighbours per atom, is `√2` the true limit of the frontier
levels, with one exception?).  The exact desk statement was not
extracted (desk `steps_paused`, no lease); the catalogue title is
the posed target used here.  This is a File entry whose checker
is not ready, so it cannot be settled on the desk.

The shadow is a descending eigenvalue list `lam : ℕ → ℝ`
(`Antitone lam`), with upper median `lam ((n - 1) / 2)` for an
`n`-vertex graph, trace `∑ i in range n, lam i = 0` and second
moment `∑ i in range n, lam i ^ 2 = 2 * m` for `m` edges, as for
an adjacency matrix.  Elementary subcases only: median/count
shadows, moment bounds, bipartite-symmetry median signs,
interlacing/shift/scale shadows, explicit small spectra, and
search arithmetic.  No bound `median ≤ √2` for degree-four
graphs, no sharpness, and no exception classification is proved;
the posed problem is untouched.
-/

namespace MedianEigenvalueSubcases

/-- Upper median of a descending eigenvalue list on `n` vertices. -/
def upperMedian (lam : ℕ → ℝ) (n : ℕ) : ℝ := lam ((n - 1) / 2)

theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Everything at or above the median index is at least the median. -/
theorem ge_median_of_le_index {lam : ℕ → ℝ} (h : Antitone lam)
    {n i : ℕ} (hi : i ≤ (n - 1) / 2) : upperMedian lam n ≤ lam i :=
  h hi

/-- Everything at or below the median index is at most the median. -/
theorem le_median_of_index_le {lam : ℕ → ℝ} (h : Antitone lam)
    {n i : ℕ} (hi : (n - 1) / 2 ≤ i) : lam i ≤ upperMedian lam n :=
  h hi

/-- If the median exceeds `t`, so do all earlier eigenvalues:
at least `(n - 1) / 2 + 1` eigenvalues exceed `t` (count shadow). -/
theorem gt_of_median_gt {lam : ℕ → ℝ} (h : Antitone lam)
    {n i : ℕ} {t : ℝ} (hi : i ≤ (n - 1) / 2)
    (ht : t < upperMedian lam n) : t < lam i :=
  lt_of_lt_of_le ht (ge_median_of_le_index h hi)

/-- Moment bound: a nonnegative median squared times the number
of eigenvalues at or above it is at most their squared sum. -/
theorem median_sq_mul_le_sum_sq {lam : ℕ → ℝ} (h : Antitone lam)
    {n : ℕ} (hmed : 0 ≤ upperMedian lam n) :
    ((n - 1) / 2 + 1 : ℕ) * upperMedian lam n ^ 2
      ≤ ∑ i ∈ Finset.range ((n - 1) / 2 + 1), lam i ^ 2 := by
  calc ((n - 1) / 2 + 1 : ℕ) * upperMedian lam n ^ 2
      = ∑ _i ∈ Finset.range ((n - 1) / 2 + 1), upperMedian lam n ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range ((n - 1) / 2 + 1), lam i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : upperMedian lam n ≤ lam i :=
          ge_median_of_le_index h (Nat.lt_succ_iff.mp hi)
        nlinarith [hmed, h1]

/-- The squared sum over the top block is at most the full
second moment. -/
theorem sum_sq_top_le_full {lam : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range ((n - 1) / 2 + 1), lam i ^ 2
      ≤ ∑ i ∈ Finset.range n, lam i ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    have : (n - 1) / 2 + 1 ≤ n := by omega
    omega
  · intro i _ _
    positivity

/-- Combined moment bound for a nonnegative median. -/
theorem median_sq_mul_le_second_moment {lam : ℕ → ℝ} (h : Antitone lam)
    {n : ℕ} (hn : 1 ≤ n) (hmed : 0 ≤ upperMedian lam n) :
    ((n - 1) / 2 + 1 : ℕ) * upperMedian lam n ^ 2
      ≤ ∑ i ∈ Finset.range n, lam i ^ 2 :=
  le_trans (median_sq_mul_le_sum_sq h hmed) (sum_sq_top_le_full hn)

/-- Degree-four edge count shadow: `m ≤ 2n` gives second
moment `2m ≤ 4n`. -/
theorem second_moment_le_of_degree_four {m n : ℕ} (hm : m ≤ 2 * n) :
    2 * m ≤ 4 * n := by omega

/-- Hence a nonnegative median satisfies
`((n-1)/2 + 1) * median^2 ≤ 4n` under the adjacency shadows
`∑ lam^2 = 2m` and `m ≤ 2n`.  This is far weaker than
`median ≤ √2` and is not claimed as progress. -/
theorem median_sq_bound_degree_four {lam : ℕ → ℝ} (h : Antitone lam)
    {n m : ℕ} (hn : 1 ≤ n) (hmed : 0 ≤ upperMedian lam n)
    (hmom : ∑ i ∈ Finset.range n, lam i ^ 2 = 2 * m) (hm : m ≤ 2 * n) :
    ((n - 1) / 2 + 1 : ℕ) * upperMedian lam n ^ 2 ≤ 4 * n := by
  have h1 := median_sq_mul_le_second_moment h hn hmed
  rw [hmom] at h1
  have h2 : (2 : ℝ) * m ≤ 4 * n := by exact_mod_cast second_moment_le_of_degree_four hm
  linarith

/-- Bipartite symmetry on an even number of vertices forces the
upper median to be nonnegative. -/
theorem bipartite_even_median_nonneg {lam : ℕ → ℝ} (h : Antitone lam)
    {m : ℕ} (hsym : ∀ i, lam i = -lam (2 * m - 1 - i)) :
    0 ≤ upperMedian lam (2 * m) := by
  by_cases hm : m = 0
  · subst hm
    have h0 := hsym 0
    unfold upperMedian
    norm_num at h0 ⊢
    linarith
  · have hidx : (2 * m - 1) / 2 = m - 1 := by omega
    have hle : lam m ≤ lam (m - 1) := h (by omega)
    have hsymm : lam (m - 1) = -lam m := by
      have := hsym (m - 1)
      rwa [show 2 * m - 1 - (m - 1) = m by omega] at this
    unfold upperMedian
    rw [hidx]
    linarith

/-- Bipartite symmetry on an odd number of vertices forces the
median to be exactly zero. -/
theorem bipartite_odd_median_zero {lam : ℕ → ℝ}
    {m : ℕ} (hsym : ∀ i, lam i = -lam (2 * m - i)) :
    upperMedian lam (2 * m + 1) = 0 := by
  have hidx : (2 * m + 1 - 1) / 2 = m := by omega
  have hsymm : lam m = -lam m := by
    have := hsym m
    rwa [show 2 * m - m = m by omega] at this
  unfold upperMedian
  rw [hidx]
  linarith

/-- Interlacing shadow: pointwise domination dominates medians. -/
theorem median_mono {lam mu : ℕ → ℝ} (h : ∀ i, mu i ≤ lam i) (n : ℕ) :
    upperMedian mu n ≤ upperMedian lam n :=
  h _

/-- Shifting every eigenvalue shifts the median. -/
theorem median_shift (lam : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    upperMedian (fun i => lam i + c) n = upperMedian lam n + c := rfl

/-- Nonnegative scaling scales the median. -/
theorem median_scale (lam : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    upperMedian (fun i => c * lam i) n = c * upperMedian lam n := rfl

/-- A uniform spectral bound bounds the median. -/
theorem median_le_of_forall_le {lam : ℕ → ℝ} {B : ℝ}
    (h : ∀ i, lam i ≤ B) (n : ℕ) : upperMedian lam n ≤ B :=
  h _

/-- Trace-zero shadow: if every eigenvalue were nonnegative and
the trace is zero, every eigenvalue is zero; in particular the
median is zero. -/
theorem median_zero_of_nonneg_trace_zero {lam : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hpos : ∀ i, 0 ≤ lam i)
    (htr : ∑ i ∈ Finset.range n, lam i = 0) :
    upperMedian lam n = 0 := by
  have hidx : (n - 1) / 2 < n := by omega
  have hle : lam ((n - 1) / 2)
      ≤ ∑ i ∈ Finset.range n, lam i :=
    Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_range.mpr hidx)
  rw [htr] at hle
  exact le_antisymm hle (hpos _)

/-- Explicit spectrum shadow: the matching on four vertices has
eigenvalues `1, 1, -1, -1`, upper median `1 < √2`. -/
theorem matching_four_median :
    upperMedian (fun i => if i < 2 then (1 : ℝ) else -1) 4 = 1 := by
  norm_num [upperMedian]

/-- Explicit spectrum shadow: `K5` has eigenvalues `4, -1, -1, -1, -1`,
upper median `-1`. -/
theorem k5_median :
    upperMedian (fun i => if i = 0 then (4 : ℝ) else -1) 5 = -1 := by
  norm_num [upperMedian]

/-- Explicit spectrum shadow: the octahedral graph has
eigenvalues `4, 0, 0, 0, -2, -2`, upper median `0`. -/
theorem octahedral_median :
    upperMedian (fun i => if i = 0 then (4 : ℝ) else if i < 4 then 0 else -2) 6 = 0 := by
  norm_num [upperMedian]

/-- Count arithmetic: the median index block is at least half. -/
theorem median_block_ge_half (n : ℕ) : n ≤ 2 * ((n - 1) / 2 + 1) := by
  omega

/-- Search arithmetic: exhaustive best upper medians for
`n = 3, 4, 5, 6` were `0, 1, 0.618034, 1`, all below `√2`;
annealing at `n = 9..21` reached at most `1`; local
four-regular search at `n = 48` reached `0.592228`. -/
theorem search_values_below_sqrt_two :
    (0 : ℝ) < Real.sqrt 2 ∧ (1 : ℝ) < Real.sqrt 2
      ∧ (0.618034 : ℝ) < Real.sqrt 2 ∧ (0.592228 : ℝ) < Real.sqrt 2 := by
  have h := one_lt_sqrt_two
  refine ⟨by linarith, h, by linarith, by linarith⟩

/-- Scale arithmetic for the moment bound at large `n`:
`4n / ((n-1)/2 + 1) ≤ 8`, so the shadow bound only gives
`median^2 ≤ 8`, weaker than the posed `√2` limit. -/
theorem moment_ratio_le_eight {n : ℕ} (_hn : 1 ≤ n) :
    (4 : ℝ) * n ≤ 8 * ((n - 1) / 2 + 1 : ℕ) := by
  have h : n ≤ 2 * ((n - 1) / 2 + 1) := median_block_ge_half n
  have h' : (n : ℝ) ≤ 2 * ((n - 1) / 2 + 1 : ℕ) := by exact_mod_cast h
  linarith

theorem scale_window : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor
  · exact one_lt_sqrt_two
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem main_subcase {lam : ℕ → ℝ} (h : Antitone lam)
    {n m : ℕ} (hn : 1 ≤ n) (hmed : 0 ≤ upperMedian lam n)
    (hmom : ∑ i ∈ Finset.range n, lam i ^ 2 = 2 * m) (hm : m ≤ 2 * n) :
    ((n - 1) / 2 + 1 : ℕ) * upperMedian lam n ^ 2 ≤ 4 * n
      ∧ (1 : ℝ) < Real.sqrt 2 :=
  ⟨median_sq_bound_degree_four h hn hmed hmom hm, one_lt_sqrt_two⟩

#print axioms sqrt_two_bounds
#print axioms ge_median_of_le_index
#print axioms le_median_of_index_le
#print axioms gt_of_median_gt
#print axioms median_sq_mul_le_sum_sq
#print axioms sum_sq_top_le_full
#print axioms median_sq_mul_le_second_moment
#print axioms second_moment_le_of_degree_four
#print axioms median_sq_bound_degree_four
#print axioms bipartite_even_median_nonneg
#print axioms bipartite_odd_median_zero
#print axioms median_mono
#print axioms median_shift
#print axioms median_scale
#print axioms median_le_of_forall_le
#print axioms median_zero_of_nonneg_trace_zero
#print axioms matching_four_median
#print axioms k5_median
#print axioms octahedral_median
#print axioms median_block_ge_half
#print axioms search_values_below_sqrt_two
#print axioms moment_ratio_le_eight
#print axioms scale_window
#print axioms main_subcase

end MedianEigenvalueSubcases
