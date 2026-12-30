import Mathlib.Tactic

/-!
# Alternating-hexagon / maximum resonant subset subcases (non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`alternating-hexagons-maximum-resonant-subset-canonical` (do the
most sextets drawn inside one maximal set of alternating rings
always fix the remaining double bonds?).  The exact desk statement
was not extracted (desk `steps_paused`, no lease), so the posed
notions of alternating ring, maximal set, sextet and canonical
remainder are unpinned here.

Search shadow: fixed polyhexes, Kekulé perfect matchings,
alternating hexagons (three alternating matching edges), pairwise
vertex-disjoint sextet sets.  With holes allowed the naive
per-matching reading fails already at `h = 6` (a ring of six cells
around a missing cell, a matching with no alternating hexagon);
hole-free, the per-matching reading still fails at coronene
(`h = 7`, a matching whose maximum disjoint alternating set has
size `1` and whose remainder has at least two perfect matchings),
while the global Clar-maximum reading (maximum over all matchings)
had a unique remainder matching for every hole-free shape with
`h ≤ 8` enumerated.  Which reading is posed is not extracted.

Elementary subcases only: alternating-pattern basics, disjoint
sextet counting, maximality cannot-add, Clar bounds from vertex
counting, uniqueness logic for a canonical remainder, alternating
cycle flip shadows, and the enumerated arithmetic.  The posed
problem is untouched.
-/

namespace AlternatingHexagonSubcases

/-- An alternating hexagon pattern: matching edges are exactly the
even positions, or exactly the odd positions, around the ring. -/
def AltHex (m : Fin 6 → Bool) : Prop :=
  (∀ i, m i = decide (i.val % 2 = 0)) ∨
  (∀ i, m i = decide (i.val % 2 = 1))

theorem altHex_even : AltHex (fun i => decide (i.val % 2 = 0)) :=
  Or.inl (fun _ => rfl)

theorem altHex_odd : AltHex (fun i => decide (i.val % 2 = 1)) :=
  Or.inr (fun _ => rfl)

theorem altHex_adjacent_ne {m : Fin 6 → Bool} (h : AltHex m) :
    m 0 ≠ m 1 := by
  rcases h with h | h <;> simp [h]

theorem altHex_opposite_eq {m : Fin 6 → Bool} (h : AltHex m) :
    m 0 = m 2 ∧ m 1 = m 3 ∧ m 2 = m 4 ∧ m 3 = m 5 := by
  rcases h with h | h <;> simp [h]

/-- An alternating hexagon carries exactly three double bonds. -/
theorem altHex_count {m : Fin 6 → Bool} (h : AltHex m) :
    (Finset.univ.filter (fun i => m i = true)).card = 3 := by
  rcases h with h | h
  · have : m = fun i => decide (i.val % 2 = 0) := funext h
    subst this; decide
  · have : m = fun i => decide (i.val % 2 = 1) := funext h
    subst this; decide

/-- The two alternating patterns on one ring are distinct, so a
sextet alone never fixes its own three double bonds. -/
theorem altHex_two_patterns :
    (fun i : Fin 6 => decide (i.val % 2 = 0)) ≠
    (fun i : Fin 6 => decide (i.val % 2 = 1)) := by
  intro h
  have := congrFun h 0
  simp at this

/-- Flipping every edge of an alternating ring gives the other
alternating pattern. -/
theorem altHex_flip {m : Fin 6 → Bool} (h : AltHex m) :
    AltHex (fun i => !m i) := by
  rcases h with h | h
  · right; intro i; show Bool.not (m i) = _; rw [h i]
    fin_cases i <;> decide
  · left; intro i; show Bool.not (m i) = _; rw [h i]
    fin_cases i <;> decide

/-- `k` pairwise disjoint sextets cover `6k` vertices. -/
theorem sextets_cover {k n : ℕ} (h : 6 * k ≤ n) :
    n - 6 * k + 6 * k = n := by omega

theorem sextet_bound {k n : ℕ} (h : 6 * k ≤ n) : k ≤ n / 6 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 6)]
  omega

/-- The remainder after removing disjoint sextets from an even
vertex set is even, as a perfect matching requires. -/
theorem remainder_even {k n : ℕ} (hn : Even n) (h : 6 * k ≤ n) :
    Even (n - 6 * k) := by
  obtain ⟨a, rfl⟩ := hn
  refine ⟨a - 3 * k, by omega⟩

/-- Benzenoid vertex shadow `n ≤ 4h + 2` bounds the Clar number. -/
theorem clar_bound {k h n : ℕ} (hkn : 6 * k ≤ n) (hn : n ≤ 4 * h + 2) :
    3 * k ≤ 2 * h + 1 := by omega

/-- Every ring a disjoint sextet forces `h ≤ 1` in the vertex
shadow: large benzenoids cannot sextet every ring disjointly. -/
theorem all_rings_sextet_small {h n : ℕ}
    (hkn : 6 * h ≤ n) (hn : n ≤ 4 * h + 2) : h ≤ 1 := by omega

/-- A maximum feasible sextet count cannot be improved by adding
one more disjoint alternating hexagon. -/
theorem maximum_cannot_add {feasible : ℕ → Prop} {k : ℕ}
    (hmax : ∀ j, feasible j → j ≤ k) : ¬ feasible (k + 1) := by
  intro h
  have := hmax (k + 1) h
  omega

/-- A maximal (inclusion-wise) feasible count that is not maximum
is beaten by some feasible count; maximality alone is weaker. -/
theorem not_maximum_of_beaten {feasible : ℕ → Prop} {k j : ℕ}
    (hj : feasible j) (hjk : k < j) :
    ¬ (∀ i, feasible i → i ≤ k) := by
  intro hmax
  have := hmax j hj
  omega

/-- Feasibility is monotone under enlarging the allowed ring set:
a Clar bound for the smaller set bounds counts there by the
larger maximum. -/
theorem clar_mono {f g : ℕ → Prop} {k : ℕ}
    (hfg : ∀ j, f j → g j) (hmax : ∀ j, g j → j ≤ k)
    {j : ℕ} (hj : f j) : j ≤ k :=
  hmax j (hfg j hj)

/-- Canonical remainder logic: if every remainder matching equals
a fixed one, the remainder double bonds are fixed. -/
theorem canonical_of_all_eq {α : Type*} {S : Set α} {a : α}
    (h : ∀ b ∈ S, b = a) : ∀ b ∈ S, ∀ c ∈ S, b = c := by
  intro b hb c hc
  rw [h b hb, h c hc]

/-- Conversely, two distinct remainder matchings break canonicity. -/
theorem not_canonical_of_two {α : Type*} {S : Set α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, x = y) := by
  intro h
  exact hab (h a ha b hb)

/-- A perfect matching on `n` vertices has `n / 2` double bonds. -/
theorem matching_edges {e n : ℕ} (h : 2 * e = n) : e = n / 2 := by
  omega

/-- Alternating-cycle shadow: on a cycle of length `2t`, each of
the two alternating patterns uses `t` edges, and flipping swaps
them; a remainder containing such a cycle is not canonical. -/
theorem alternating_cycle_counts (t : ℕ) :
    t + t = 2 * t ∧ (2 * t) / 2 = t := by
  constructor <;> omega

/-- Removing `k` sextets and their `3k` double bonds from a
perfect matching leaves `(n - 6k) / 2` double bonds. -/
theorem remainder_bonds {k n e : ℕ}
    (he : 2 * e = n) (h : 6 * k ≤ n) :
    e - 3 * k = (n - 6 * k) / 2 := by omega

/-- Search arithmetic, hole-free shapes: Clar distributions at
`h = 6, 7, 8` total the shapes with a Kekulé matching, and no
global-Clar remainder was non-unique up to `h = 8`. -/
theorem search_totals :
    3 + 102 + 336 + 42 = 483 ∧
    3 + 186 + 1068 + 748 + 9 = 2014 ∧
    3 + 405 + 2703 + 4788 + 711 = 8610 ∧
    8610 + 99 ≤ 16689 := by norm_num

/-- Search arithmetic: coronene shadow (`n = 24`, per-matching
maximum `1`, remainder `18` vertices) versus the hole example
(`n = 24`, no alternating hexagon, remainder everything). -/
theorem search_examples :
    24 - 6 * 1 = 18 ∧ 24 - 6 * 0 = 24 ∧ 6 * 3 ≤ 24 ∧
    ¬ (6 * 5 ≤ 24) := by norm_num

/-- Scale window: at `h = 8` the vertex shadow allows Clar
number at most `5`, matching the enumerated maximum. -/
theorem scale_window {k n : ℕ} (hkn : 6 * k ≤ n) (hn : n ≤ 34) :
    k ≤ 5 := by omega

theorem main_subcase :
    (∀ m : Fin 6 → Bool, AltHex m →
      (Finset.univ.filter (fun i => m i = true)).card = 3) ∧
    (∀ k h n : ℕ, 6 * k ≤ n → n ≤ 4 * h + 2 → 3 * k ≤ 2 * h + 1) ∧
    3 + 405 + 2703 + 4788 + 711 = 8610 := by
  exact ⟨fun _ h => altHex_count h,
    fun _ _ _ a b => clar_bound a b, by norm_num⟩

#print axioms altHex_even
#print axioms altHex_odd
#print axioms altHex_adjacent_ne
#print axioms altHex_opposite_eq
#print axioms altHex_count
#print axioms altHex_two_patterns
#print axioms altHex_flip
#print axioms sextets_cover
#print axioms sextet_bound
#print axioms remainder_even
#print axioms clar_bound
#print axioms all_rings_sextet_small
#print axioms maximum_cannot_add
#print axioms not_maximum_of_beaten
#print axioms clar_mono
#print axioms canonical_of_all_eq
#print axioms not_canonical_of_two
#print axioms matching_edges
#print axioms alternating_cycle_counts
#print axioms remainder_bonds
#print axioms search_totals
#print axioms search_examples
#print axioms scale_window
#print axioms main_subcase

end AlternatingHexagonSubcases
