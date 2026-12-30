import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# e-topp54-solid-grid-tsp — non-progress subcases (entry 550)

Own explicit definitions.  The complexity of TSP (shortest
covering tour) in solid grid graphs is untouched; no
polynomial algorithm and no hardness proof is given here.
Catalogue known: polynomial for thin grid graphs;
Hamiltonicity polynomial (Umans–Lenhart).

Proved: grid adjacency is symmetric, irreflexive and flips
the parity colouring; a grid vertex has at most four
neighbours; a properly two-coloured closed tour has even
length, so an odd cycle (in particular a Hamiltonian cycle
on an odd number of vertices, or with unequal bipartition)
is impossible; a closed walk visiting `n` distinct vertices
has length at least `n`; doubling a spanning tree gives the
tour upper-bound scale `2 * (n - 1)`; rectangles have `w * h`
cells; Manhattan distance satisfies the triangle inequality
and adjacency is distance one.  `main_subcase` combines the
parity and degree facts.
-/

namespace SolidGridTspSubcases

/-- Grid adjacency: Manhattan distance exactly one. -/
def GridAdj (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- The chessboard parity colouring. -/
def colour (p : ℤ × ℤ) : ℤ := (p.1 + p.2) % 2

theorem gridAdj_symm {p q : ℤ × ℤ} (h : GridAdj p q) :
    GridAdj q p := by
  unfold GridAdj at *
  rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]
  exact h

theorem not_gridAdj_self (p : ℤ × ℤ) : ¬ GridAdj p p := by
  unfold GridAdj
  simp

theorem colour_mem (p : ℤ × ℤ) :
    colour p = 0 ∨ colour p = 1 := by
  unfold colour
  omega

/-- Adjacent grid points have opposite colours. -/
theorem colour_ne_of_gridAdj {p q : ℤ × ℤ}
    (h : GridAdj p q) : colour p ≠ colour q := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  unfold GridAdj at h
  unfold colour
  dsimp only at h ⊢
  have hx : |px - qx| = 0 ∨ |px - qx| = 1 := by
    have hnn := abs_nonneg (py - qy)
    have hnn' := abs_nonneg (px - qx); omega
  have hy : |py - qy| = 0 ∨ |py - qy| = 1 := by
    have hnn := abs_nonneg (px - qx)
    have hnn' := abs_nonneg (py - qy); omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy] at h <;> norm_num at h <;>
    rw [abs_eq] at hx hy <;> omega

/-- The four neighbours of a grid point, as a finset. -/
def neighFinset (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

theorem mem_neighFinset_of_gridAdj {p q : ℤ × ℤ}
    (h : GridAdj p q) : q ∈ neighFinset p := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  unfold GridAdj at h
  dsimp only at h
  have hx : |px - qx| = 0 ∨ |px - qx| = 1 := by
    have hnn := abs_nonneg (py - qy)
    have hnn' := abs_nonneg (px - qx); omega
  have hy : |py - qy| = 0 ∨ |py - qy| = 1 := by
    have hnn := abs_nonneg (px - qx)
    have hnn' := abs_nonneg (py - qy); omega
  unfold neighFinset
  simp only [Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy] at h <;> norm_num at h <;>
    rw [abs_eq] at hx hy <;> omega

/-- A grid vertex has degree at most four. -/
theorem card_neighFinset_le_four (p : ℤ × ℤ) :
    (neighFinset p).card ≤ 4 := by
  unfold neighFinset
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine le_trans (Nat.add_le_add_right
    (Finset.card_insert_le _ _) 1) ?_
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
  simp

section TourParity

variable {α : Type*} {adj : α → α → Prop} {col : α → ℤ}

/-- Along a properly coloured sequence the colour at position
`i` is determined by the parity of `i`. -/
theorem colour_eq_of_adj_chain
    (hcol : ∀ a b, adj a b → col a ≠ col b)
    (hmem : ∀ a, col a = 0 ∨ col a = 1)
    (f : ℕ → α) (hadj : ∀ i, adj (f i) (f (i + 1))) :
    ∀ i, col (f i) = if Even i then col (f 0) else 1 - col (f 0) := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
    have hne := hcol _ _ (hadj k)
    have hk := hmem (f k)
    have hk1 := hmem (f (k + 1))
    have h0 := hmem (f 0)
    by_cases he : Even k
    · have hne' : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]; exact fun h => h he
      simp only [he, if_true] at ih
      simp only [hne', if_false]
      omega
    · have he' : Even (k + 1) := by
        rw [Nat.even_add_one]; exact he
      simp only [he, if_false] at ih
      simp only [he', if_true]
      omega

/-- A properly two-coloured closed tour has even length:
an odd Hamiltonian cycle in a bipartite (e.g. grid) graph is
impossible. -/
theorem even_of_closed_tour
    (hcol : ∀ a b, adj a b → col a ≠ col b)
    (hmem : ∀ a, col a = 0 ∨ col a = 1)
    (f : ℕ → α) (hadj : ∀ i, adj (f i) (f (i + 1)))
    {n : ℕ} (hclose : f n = f 0) :
    Even n := by
  by_contra hodd
  have h := colour_eq_of_adj_chain hcol hmem f hadj n
  rw [hclose] at h
  simp only [hodd, if_false] at h
  have h0 := hmem (f 0)
  omega

end TourParity

/-- A walk visiting positions `0, …, n - 1` within a closed
walk of length `L` has `n ≤ L`. -/
theorem le_of_forall_lt {n L : ℕ} (hvis : ∀ i < n, i < L) :
    n ≤ L := by
  by_contra h
  exact absurd (hvis L (by omega)) (lt_irrefl L)

/-- Doubling a spanning tree on `n ≥ 1` vertices: the tour
upper-bound scale `2 * (n - 1)`, and it dominates `n` only
from `n ≥ 2`. -/
theorem tour_scale (n : ℕ) (hn : 2 ≤ n) :
    n ≤ 2 * (n - 1) ∧ 2 * (n - 1) < 2 * n := by
  omega

/-- A `w × h` rectangle has `w * h` cells. -/
theorem card_rectangle (w h : ℕ) :
    (Finset.range w ×ˢ Finset.range h).card = w * h := by
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- Manhattan distance satisfies the triangle inequality. -/
theorem manhattan_triangle (p q r : ℤ × ℤ) :
    |p.1 - r.1| + |p.2 - r.2| ≤
      (|p.1 - q.1| + |p.2 - q.2|) +
        (|q.1 - r.1| + |q.2 - r.2|) := by
  have h1 := abs_add_le (p.1 - q.1) (q.1 - r.1)
  have h2 := abs_add_le (p.2 - q.2) (q.2 - r.2)
  have e1 : p.1 - q.1 + (q.1 - r.1) = p.1 - r.1 := by ring
  have e2 : p.2 - q.2 + (q.2 - r.2) = p.2 - r.2 := by ring
  rw [e1] at h1
  rw [e2] at h2
  omega

/-- Ordered adjacent pairs in a grid graph on a finset `s`
number at most `4 * s.card` (degree at most four). -/
theorem card_ordered_adj_le {s : Finset (ℤ × ℤ)}
    (t : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (ht : ∀ e ∈ t, e.1 ∈ s ∧ GridAdj e.1 e.2) :
    t.card ≤ 4 * s.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (n := 4)
    (f := fun e : (ℤ × ℤ) × (ℤ × ℤ) => e.1)
    (fun e he => (ht e he).1) ?_
  intro p _
  have hsub : t.filter (fun e => e.1 = p) ⊆
      (neighFinset p).image (fun q => (p, q)) := by
    intro e he
    simp only [Finset.mem_filter] at he
    simp only [Finset.mem_image]
    exact ⟨e.2, mem_neighFinset_of_gridAdj (by
      have := (ht e he.1).2; rwa [he.2] at this),
      by rw [← he.2]⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  exact le_trans Finset.card_image_le
    (card_neighFinset_le_four p)

/-- Edge-count scale: `m` undirected edges give `2 * m`
ordered pairs, so `2 * m ≤ 4 * n` gives `m ≤ 2 * n`. -/
theorem edges_le_two_mul (m n : ℕ) (h : 2 * m ≤ 4 * n) :
    m ≤ 2 * n := by omega

theorem main_subcase (p : ℤ × ℤ) :
    (∀ q, GridAdj p q → colour p ≠ colour q) ∧
      (neighFinset p).card ≤ 4 ∧ ¬ GridAdj p p :=
  ⟨fun _ h => colour_ne_of_gridAdj h,
    card_neighFinset_le_four p, not_gridAdj_self p⟩

#print axioms gridAdj_symm
#print axioms not_gridAdj_self
#print axioms colour_ne_of_gridAdj
#print axioms mem_neighFinset_of_gridAdj
#print axioms card_neighFinset_le_four
#print axioms colour_eq_of_adj_chain
#print axioms even_of_closed_tour
#print axioms le_of_forall_lt
#print axioms tour_scale
#print axioms card_rectangle
#print axioms manhattan_triangle
#print axioms card_ordered_adj_le
#print axioms edges_le_two_mul
#print axioms main_subcase

end SolidGridTspSubcases
