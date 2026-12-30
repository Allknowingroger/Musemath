import Mathlib.Tactic

/-!
# Nut fullerene / odd frustration subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`nut-fullerene-odd-frustration-only-c42` (is there just one nut
fullerene with odd frustration?).  The exact desk statement was
not extracted (File entry, explicit lease `not_available`), so
the posed notions of nut fullerene and frustration are unpinned
here.  Shadow used in search: a nut graph has adjacency nullity
one with a nowhere-zero kernel vector; frustration index is the
least number of edges inside the parts of a bipartition
(`|E| - maxcut`).

Search shadow: symmetric/nanotube/Goldberg fullerenes and random
fullerenes sampled by dual-triangulation edge flips.  Nut
fullerenes were rare: one sampled C42 was nut with frustration
index 7 (odd), one sampled C44 was nut with frustration index 6
(even), and no other sampled fullerene at C40--C80 was nut.
That is consistent with, but does not prove, the posed claim.

Elementary subcases only: kernel-vector sign basics, scaling,
a bipartite-signing obstruction to one-dimensional kernel,
frustration counting/parity, the pentagon incidence lower bound
`f ≥ 6` (so odd frustration means `f ≥ 7`), fullerene Euler
arithmetic, and the search arithmetic.  The posed problem is
untouched.
-/

namespace NutFullereneSubcases

variable {ι : Type*}

/-- Nut shadow: a nowhere-zero vector whose neighbour sums all
vanish (kernel vector of the adjacency matrix, nullity itself
not formalised). -/
def NutVector (N : ι → Finset ι) (x : ι → ℝ) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i, ∑ j ∈ N i, x j = 0

theorem nut_nonzero {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) (i : ι) : x i ≠ 0 := h.1 i

theorem nut_neighbour_sum {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) (i : ι) : ∑ j ∈ N i, x j = 0 := h.2 i

/-- Scaling a nut vector by a nonzero constant keeps it nut. -/
theorem nut_smul {N : ι → Finset ι} {x : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : NutVector N x) :
    NutVector N (fun i => c * x i) := by
  refine ⟨fun i => mul_ne_zero hc (h.1 i), fun i => ?_⟩
  rw [← Finset.mul_sum, h.2 i, mul_zero]

theorem nut_neg {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) : NutVector N (fun i => -x i) := by
  simpa using nut_smul (by norm_num : (-1 : ℝ) ≠ 0) h

/-- Every vertex with a neighbour has a positive-valued
neighbour: the neighbour sum vanishes and no value is zero. -/
theorem nut_exists_pos_neighbour {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) {i : ι} (hne : (N i).Nonempty) :
    ∃ j ∈ N i, 0 < x j := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ N i, x j < 0 :=
    fun j hj => lt_of_le_of_ne (hcon j hj) (h.1 j)
  have := Finset.sum_neg hlt hne
  rw [h.2 i] at this
  exact lt_irrefl 0 this

/-- Every vertex with a neighbour has a negative-valued
neighbour. -/
theorem nut_exists_neg_neighbour {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) {i : ι} (hne : (N i).Nonempty) :
    ∃ j ∈ N i, x j < 0 := by
  by_contra hcon
  push Not at hcon
  have hgt : ∀ j ∈ N i, 0 < x j :=
    fun j hj => lt_of_le_of_ne (hcon j hj) (Ne.symm (h.1 j))
  have := Finset.sum_pos hgt hne
  rw [h.2 i] at this
  exact lt_irrefl 0 this

/-- Both signs occur among the neighbours of every vertex with a
neighbour, so a nut vector is never locally one-signed. -/
theorem nut_neighbours_both_signs {N : ι → Finset ι} {x : ι → ℝ}
    (h : NutVector N x) {i : ι} (hne : (N i).Nonempty) :
    (∃ j ∈ N i, 0 < x j) ∧ ∃ j ∈ N i, x j < 0 :=
  ⟨nut_exists_pos_neighbour h hne, nut_exists_neg_neighbour h hne⟩

/-- Bipartite-signing obstruction shadow: if a signing taking
both values `1` and `-1` flips a nut vector to a scalar multiple
of itself, that is impossible.  Hence the signed flip of a nut
vector on a bipartite graph is a second, independent kernel
vector, against nullity one. -/
theorem nut_sign_flip_not_smul {x s : ι → ℝ} {c : ℝ}
    (hx : ∀ i, x i ≠ 0)
    {a b : ι} (ha : s a = 1) (hb : s b = -1)
    (h : ∀ i, s i * x i = c * x i) : False := by
  have hca : c = 1 := by
    have h1 := h a; rw [ha] at h1
    apply mul_right_cancel₀ (hx a)
    simpa using h1.symm
  have hcb : c = -1 := by
    have h1 := h b; rw [hb] at h1
    apply mul_right_cancel₀ (hx b)
    simpa using h1.symm
  rw [hca] at hcb; norm_num at hcb

/-- Frustration counting shadow: frustrated plus cut edges are
all the edges. -/
theorem frustration_add_cut {f cut e : ℕ} (h : f + cut = e) :
    cut = e - f ∧ f = e - cut := by omega

/-- Parity shadow: at C42 a cubic fullerene has 63 edges, so
odd frustration is the same as even cut. -/
theorem c42_parity {f cut : ℕ} (h : f + cut = 63) :
    Odd f ↔ Even cut := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨31 - k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨31 - k, by omega⟩

/-- Pentagon incidence bound shadow: each of the twelve
pentagonal faces needs a frustrated edge and each edge lies in
at most two faces, so frustration is at least six. -/
theorem frustration_ge_six {f : ℕ} (h : 12 ≤ 2 * f) : 6 ≤ f := by
  omega

/-- Odd frustration therefore means frustration at least seven,
the value found for the sampled nut C42. -/
theorem odd_frustration_ge_seven {f : ℕ} (h : 12 ≤ 2 * f)
    (hodd : Odd f) : 7 ≤ f := by
  obtain ⟨k, hk⟩ := hodd; omega

/-- A bipartite shadow has frustration zero, hence even: odd
frustration forces non-bipartiteness in this counting. -/
theorem bipartite_frustration_even {f : ℕ} (h : f = 0) :
    Even f := by rw [h]; exact ⟨0, rfl⟩

/-- Random-partition shadow: some bipartition frustrates at
most half the edges, recorded as arithmetic. -/
theorem frustration_le_half {f e : ℕ} (h : 2 * f ≤ e) :
    f ≤ e / 2 := by omega

/-- Fullerene Euler arithmetic shadow: twelve pentagons and
`h` hexagons give `n = 20 + 2h` vertices. -/
theorem fullerene_vertices {n h : ℕ} (hn : n = 20 + 2 * h) :
    Even n ∧ 20 ≤ n := ⟨⟨10 + h, by omega⟩, by omega⟩

/-- At C42 the hexagon count is eleven and the edge count of a
cubic graph is 63. -/
theorem c42_counts : 42 = 20 + 2 * 11 ∧ 3 * 42 / 2 = 63 := by
  norm_num

/-- Cubic edge count shadow. -/
theorem cubic_edges {n e : ℕ} (h : 2 * e = 3 * n) (hn : Even n) :
    e = 3 * (n / 2) := by
  obtain ⟨k, hk⟩ := hn; omega

/-- Search arithmetic: sampled nut fullerenes were one C42 with
frustration 7 and one C44 with frustration 6; random C80
frustrations ranged 8 to 11 with both parities. -/
theorem search_arithmetic :
    Odd 7 ∧ Even 6 ∧ 8 ≤ 9 ∧ 9 ≤ 11 ∧
    29 + 1 = 30 ∧ 182 + 14 + 3 + 1 = 200 := by
  refine ⟨⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Scale window: odd frustration at least seven and at most
the C42 random-partition bound 31 leaves the sampled value 7
at the very bottom of the possible odd range. -/
theorem scale_window {f : ℕ} (h1 : 12 ≤ 2 * f) (hodd : Odd f)
    (h2 : 2 * f ≤ 63) : 7 ≤ f ∧ f ≤ 31 := by
  obtain ⟨k, hk⟩ := hodd; omega

theorem main_subcase :
    (∀ f : ℕ, 12 ≤ 2 * f → Odd f → 7 ≤ f) ∧
    (∀ f cut : ℕ, f + cut = 63 → (Odd f ↔ Even cut)) ∧
    Odd 7 ∧ Even 6 := by
  exact ⟨fun f h hodd => odd_frustration_ge_seven h hodd,
    fun f cut h => c42_parity h,
    ⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩

#print axioms nut_nonzero
#print axioms nut_neighbour_sum
#print axioms nut_smul
#print axioms nut_neg
#print axioms nut_exists_pos_neighbour
#print axioms nut_exists_neg_neighbour
#print axioms nut_neighbours_both_signs
#print axioms nut_sign_flip_not_smul
#print axioms frustration_add_cut
#print axioms c42_parity
#print axioms frustration_ge_six
#print axioms odd_frustration_ge_seven
#print axioms bipartite_frustration_even
#print axioms frustration_le_half
#print axioms fullerene_vertices
#print axioms c42_counts
#print axioms cubic_edges
#print axioms search_arithmetic
#print axioms scale_window
#print axioms main_subcase

end NutFullereneSubcases
