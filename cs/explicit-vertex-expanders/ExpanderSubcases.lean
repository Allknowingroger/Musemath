import Mathlib.Tactic

/-!
# explicit-vertex-expanders — subcases (explicitly non-progress)

Stated problem (title): explicit vertex expanders with expansion
`d - 2 - δ`.  Own explicit definitions below; not claimed as a
proof of the posed target.  No explicit family and no expansion
theorem is formalised; only elementary shadows: neighbourhood and
boundary counting, the degree upper bound on boundary size, the
size restriction expansion imposes, and the loss forced by an
adjacent pair or a clique (internal neighbours cannot contribute
to the boundary).

Genuine attempt (side probe, expander131_search.py, not
formalised): minimum `|N(S) \ S| / |S|` over small sets
(exact for `|S| ≤ 3`, clustered/random sampling above) was, at
`|S| = 10`, about 0.2 for a 64-cycle, 2.1 for the 6-cube,
1.4–1.5 for Margulis–Gabber–Galil graphs on 64/256 vertices, and
4.4 for a random near-8-regular graph on 256 vertices (5.0–5.5
for `|S| ≤ 5`), still below the `d - 2 = 6` scale.  No explicit
construction and no obstruction found.
-/

namespace ExpanderSubcases

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Neighbourhood of a set: vertices adjacent to some member. -/
def neigh (S : Finset V) : Finset V :=
  Finset.univ.filter (fun w => ∃ v ∈ S, adj v w)

/-- Vertex boundary: neighbours outside the set. -/
def boundary (S : Finset V) : Finset V := neigh adj S \ S

/-- External neighbours of one vertex relative to `S`. -/
def extNeigh (S : Finset V) (v : V) : Finset V :=
  (Finset.univ.filter (adj v)) \ S

/-- `k`-expansion of `S`, in integer form `k * |S| ≤ |∂S|`. -/
def Expands (k : ℕ) (S : Finset V) : Prop :=
  k * S.card ≤ (boundary adj S).card

omit [DecidableEq V] in
theorem mem_neigh {S : Finset V} {w : V} :
    w ∈ neigh adj S ↔ ∃ v ∈ S, adj v w := by
  simp [neigh]

theorem mem_boundary {S : Finset V} {w : V} :
    w ∈ boundary adj S ↔ (∃ v ∈ S, adj v w) ∧ w ∉ S := by
  simp [boundary, neigh]

theorem boundary_disjoint (S : Finset V) :
    Disjoint (boundary adj S) S := Finset.sdiff_disjoint

theorem card_boundary_le (S : Finset V) :
    (boundary adj S).card + S.card ≤ Fintype.card V := by
  have h : boundary adj S ∪ S ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card h
  rw [Finset.card_univ, Finset.card_union_of_disjoint
    (boundary_disjoint adj S)] at hcard
  exact hcard

/-- Expansion forces the set to be a small fraction of the graph:
`(k+1) * |S| ≤ n`. -/
theorem expands_size_le {k : ℕ} {S : Finset V} (h : Expands adj k S) :
    (k + 1) * S.card ≤ Fintype.card V := by
  have h1 := card_boundary_le adj S
  unfold Expands at h
  nlinarith [h, h1]

omit [DecidableEq V] in
theorem neigh_mono {S T : Finset V} (h : S ⊆ T) :
    neigh adj S ⊆ neigh adj T := by
  intro w hw
  rw [mem_neigh] at hw ⊢
  obtain ⟨v, hv, hadj⟩ := hw
  exact ⟨v, h hv, hadj⟩

theorem boundary_union_subset (S T : Finset V) :
    boundary adj (S ∪ T) ⊆ boundary adj S ∪ boundary adj T := by
  intro w hw
  rw [mem_boundary] at hw
  obtain ⟨⟨v, hv, hadj⟩, hwS⟩ := hw
  rw [Finset.mem_union] at hv
  rw [Finset.mem_union, mem_boundary, mem_boundary]
  rcases hv with hv | hv
  · exact Or.inl ⟨⟨v, hv, hadj⟩, fun h => hwS (Finset.mem_union_left T h)⟩
  · exact Or.inr ⟨⟨v, hv, hadj⟩, fun h => hwS (Finset.mem_union_right S h)⟩

theorem card_boundary_union_le (S T : Finset V) :
    (boundary adj (S ∪ T)).card ≤
      (boundary adj S).card + (boundary adj T).card :=
  le_trans (Finset.card_le_card (boundary_union_subset adj S T))
    (Finset.card_union_le _ _)

theorem boundary_eq_empty_iff (S : Finset V) :
    boundary adj S = ∅ ↔ ∀ v ∈ S, ∀ w, adj v w → w ∈ S := by
  constructor
  · intro h v hv w hadj
    by_contra hw
    have : w ∈ boundary adj S := by
      rw [mem_boundary]; exact ⟨⟨v, hv, hadj⟩, hw⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty w)
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    rw [mem_boundary] at hw
    obtain ⟨v, hv, hadj⟩ := hw.1
    exact hw.2 (h v hv w hadj)

theorem boundary_empty_of_no_edges (h : ∀ v w, ¬ adj v w) (S : Finset V) :
    boundary adj S = ∅ := by
  rw [boundary_eq_empty_iff]
  intro v _ w hadj
  exact absurd hadj (h v w)

/-- In a complete graph a nonempty proper set has boundary exactly
its complement. -/
theorem boundary_complete {S : Finset V} (hS : S.Nonempty) :
    boundary (fun v w => v ≠ w) S = Finset.univ \ S := by
  ext w
  simp only [mem_boundary, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, hw⟩; exact hw
  · intro hw
    obtain ⟨v, hv⟩ := hS
    exact ⟨⟨v, hv, fun h => hw (h ▸ hv)⟩, hw⟩

/-- The boundary is covered by the external neighbourhoods of the
members of `S`. -/
theorem boundary_subset_biUnion_ext (S : Finset V) :
    boundary adj S ⊆ S.biUnion (extNeigh adj S) := by
  intro w hw
  rw [mem_boundary] at hw
  obtain ⟨⟨v, hv, hadj⟩, hwS⟩ := hw
  rw [Finset.mem_biUnion]
  exact ⟨v, hv, by simp [extNeigh, hadj, hwS]⟩

/-- Degree bound: if every degree is at most `d`, the boundary of
`S` has at most `d * |S|` vertices. -/
theorem card_boundary_le_mul_degree {d : ℕ} {S : Finset V}
    (hdeg : ∀ v, (Finset.univ.filter (adj v)).card ≤ d) :
    (boundary adj S).card ≤ d * S.card := by
  calc (boundary adj S).card
      ≤ (S.biUnion (extNeigh adj S)).card :=
        Finset.card_le_card (boundary_subset_biUnion_ext adj S)
    _ ≤ ∑ v ∈ S, (extNeigh adj S v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, d := by
        apply Finset.sum_le_sum
        intro v _
        exact le_trans (Finset.card_le_card Finset.sdiff_subset) (hdeg v)
    _ = d * S.card := by simp [Finset.sum_const, mul_comm]

/-- A singleton's boundary is its neighbourhood (no loops). -/
theorem boundary_singleton (hirr : ∀ v, ¬ adj v v) (v : V) :
    boundary adj {v} = Finset.univ.filter (adj v) := by
  ext w
  simp only [mem_boundary, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, hu, hadj⟩, -⟩
    rwa [hu] at hadj
  · intro hadj
    exact ⟨⟨v, rfl, hadj⟩, fun h => hirr v (h ▸ hadj)⟩

/-- Expansion of a singleton is at most its degree. -/
theorem expands_singleton_le_degree {k d : ℕ} {v : V}
    (hirr : ∀ v, ¬ adj v v)
    (hdeg : (Finset.univ.filter (adj v)).card ≤ d)
    (h : Expands adj k {v}) : k ≤ d := by
  unfold Expands at h
  rw [boundary_singleton adj hirr v, Finset.card_singleton, mul_one] at h
  exact le_trans h hdeg

/-- External neighbours of a clique member: the other clique
members use up degree without contributing to the boundary, so
`|extNeigh S v| + (|S| - 1) ≤ degree v`. -/
theorem extNeigh_add_card_sub_one_le_degree {S : Finset V} {v : V}
    (hv : v ∈ S)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b) :
    (extNeigh adj S v).card + (S.card - 1) ≤
      (Finset.univ.filter (adj v)).card := by
  have hsub : extNeigh adj S v ∪ (S \ {v}) ⊆ Finset.univ.filter (adj v) := by
    intro w hw
    rw [Finset.mem_union] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with hw | hw
    · exact (Finset.mem_sdiff.mp hw).1 |> Finset.mem_filter.mp |>.2
    · have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hwv : w ≠ v := by
        have := (Finset.mem_sdiff.mp hw).2
        simpa using this
      exact hclique v hv w hwS (Ne.symm hwv)
  have hdisj : Disjoint (extNeigh adj S v) (S \ {v}) := by
    rw [Finset.disjoint_left]
    intro w hw hwS
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hwS).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hS : (S \ {v}).card = S.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv),
      Finset.card_singleton]
  omega

/-- Clique loss: a clique `S` in a graph of maximum degree `d`
has boundary at most `|S| * (d - (|S| - 1))` in the form
`|∂S| + |S| * (|S| - 1) ≤ d * |S|`.  In particular an adjacent
pair expanding by `k` forces `k + 1 ≤ d`: internal edges are
exactly what the `d - 2 - δ` target must overcome. -/
theorem clique_boundary_add_le {d : ℕ} {S : Finset V}
    (hdeg : ∀ v, (Finset.univ.filter (adj v)).card ≤ d)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b) :
    (boundary adj S).card + S.card * (S.card - 1) ≤ d * S.card := by
  have h1 : (boundary adj S).card ≤ ∑ v ∈ S, (extNeigh adj S v).card :=
    le_trans (Finset.card_le_card (boundary_subset_biUnion_ext adj S))
      Finset.card_biUnion_le
  have h2 : ∑ v ∈ S, ((extNeigh adj S v).card + (S.card - 1)) ≤
      ∑ _v ∈ S, d := by
    apply Finset.sum_le_sum
    intro v hv
    exact le_trans
      (extNeigh_add_card_sub_one_le_degree adj hv hclique) (hdeg v)
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  nlinarith [h1, h2]

theorem expands_pair_add_one_le_degree {k d : ℕ} {v w : V}
    (hvw : v ≠ w) (hadj : adj v w) (hadj' : adj w v)
    (hdeg : ∀ u, (Finset.univ.filter (adj u)).card ≤ d)
    (h : Expands adj k {v, w}) : k + 1 ≤ d := by
  have hclique : ∀ a ∈ ({v, w} : Finset V), ∀ b ∈ ({v, w} : Finset V),
      a ≠ b → adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj'
    · exact absurd rfl hab
  have hbound := clique_boundary_add_le adj hdeg hclique
  have hcard : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
  unfold Expands at h
  rw [hcard] at h hbound
  omega

theorem main_subcase {k d : ℕ} {S : Finset V} {v w : V}
    (hdeg : ∀ u, (Finset.univ.filter (adj u)).card ≤ d)
    (hS : Expands adj k S)
    (hvw : v ≠ w) (hadj : adj v w) (hadj' : adj w v)
    (hpair : Expands adj k {v, w}) :
    (k + 1) * S.card ≤ Fintype.card V ∧
      (boundary adj S).card ≤ d * S.card ∧ k + 1 ≤ d :=
  ⟨expands_size_le adj hS, card_boundary_le_mul_degree adj hdeg,
    expands_pair_add_one_le_degree adj hvw hadj hadj' hdeg hpair⟩

#print axioms mem_boundary
#print axioms card_boundary_le
#print axioms expands_size_le
#print axioms boundary_union_subset
#print axioms card_boundary_union_le
#print axioms boundary_eq_empty_iff
#print axioms boundary_complete
#print axioms card_boundary_le_mul_degree
#print axioms boundary_singleton
#print axioms expands_singleton_le_degree
#print axioms extNeigh_add_card_sub_one_le_degree
#print axioms clique_boundary_add_le
#print axioms expands_pair_add_one_le_degree
#print axioms main_subcase

end ExpanderSubcases
