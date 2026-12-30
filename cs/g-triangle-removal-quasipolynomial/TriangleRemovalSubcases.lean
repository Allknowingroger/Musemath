import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Non-progress subcases for `g-triangle-removal-quasipolynomial`, under own
explicit definitions.  The posed question -- a quasipolynomial bound for
the triangle removal lemma (catalogue known: tower of height
`O(log 1/ε)`, Fox 2011; lower bound `ε ^ Ω(log 1/ε)`, Behrend) -- is
untouched.  What is proved here is only the elementary deletion-counting
shadow around it: pairwise edge-disjoint triangles each force a distinct
deleted edge, one deleted edge per triangle always suffices, a bipartite
graph is triangle-free, the Ruzsa--Szemerédi / Behrend-type construction
core (a progression-free set gives edge-disjoint triangles, with the
exact density identity `δ ^ 2 = (|A| / 3) * ε`), a triangle-count bound,
and quasipolynomial scale arithmetic.
-/

open Finset

namespace TriangleRemovalSubcases

variable {α : Type*} [DecidableEq α]

/-- Pairwise disjoint members of a family each force a distinct element
of any hitting set.  Applied to the edge sets of pairwise edge-disjoint
triangles: any edge-deletion set making the graph triangle-free has at
least as many edges as there are such triangles. -/
theorem card_le_card_of_pairwiseDisjoint_hitting
    (T : Finset (Finset α)) (H : Finset α)
    (hdisj : (T : Set (Finset α)).PairwiseDisjoint id)
    (hhit : ∀ S ∈ T, ∃ x ∈ S, x ∈ H) :
    T.card ≤ H.card := by
  have h1 : T.card ≤ (T.biUnion fun S => S ∩ H).card := by
    apply Finset.card_le_card_biUnion
    · intro S hS S' hS' hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hdisj hS hS' hne)
    · intro S hS
      obtain ⟨x, hxS, hxH⟩ := hhit S hS
      exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxH⟩⟩
  have h2 : (T.biUnion fun S => S ∩ H) ⊆ H := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
    obtain ⟨S, _, _, hxH⟩ := hx
    exact hxH
  exact le_trans h1 (Finset.card_le_card h2)

/-- One chosen element per member always hits the whole family: deleting
one edge from each triangle suffices, so the deletion number is at most
the number of triangles. -/
theorem exists_hitting_card_le [Inhabited α]
    (T : Finset (Finset α)) (hne : ∀ S ∈ T, S.Nonempty) :
    ∃ H : Finset α, (∀ S ∈ T, ∃ x ∈ S, x ∈ H) ∧ H.card ≤ T.card := by
  classical
  let f : Finset α → α := fun S =>
    if h : S.Nonempty then Classical.choose h else default
  refine ⟨T.image f, ?_, Finset.card_image_le⟩
  intro S hS
  have hneS := hne S hS
  have hf : f S = Classical.choose hneS := dif_pos hneS
  exact ⟨f S, hf ▸ Classical.choose_spec hneS, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩

/-- The deletion sandwich for pairwise disjoint nonempty members: every
hitting set has at least `T.card` elements, and some hitting set has at
most `T.card`.  For edge-disjoint triangles the minimum deletion number
therefore equals the number of triangles. -/
theorem hitting_sandwich [Inhabited α]
    (T : Finset (Finset α))
    (hdisj : (T : Set (Finset α)).PairwiseDisjoint id)
    (hne : ∀ S ∈ T, S.Nonempty) :
    (∀ H : Finset α, (∀ S ∈ T, ∃ x ∈ S, x ∈ H) → T.card ≤ H.card) ∧
      ∃ H : Finset α, (∀ S ∈ T, ∃ x ∈ S, x ∈ H) ∧ H.card ≤ T.card :=
  ⟨fun H hH => card_le_card_of_pairwiseDisjoint_hitting T H hdisj hH,
    exists_hitting_card_le T hne⟩

omit [DecidableEq α] in
/-- A bipartite graph (edges only between opposite colours) contains no
triangle: three vertices, two colours, two of them share a colour. -/
theorem bipartite_no_triangle {Adj : α → α → Prop} (c : α → Bool)
    (h : ∀ x y, Adj x y → c x ≠ c y) (x y z : α) :
    ¬ (Adj x y ∧ Adj y z ∧ Adj x z) := by
  rintro ⟨hxy, hyz, hxz⟩
  have h1 := h x y hxy
  have h2 := h y z hyz
  have h3 := h x z hxz
  cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all

/-- A triangle, as a three-element pairwise-adjacent set. -/
def IsTriangle (Adj : α → α → Prop) (S : Finset α) : Prop :=
  S.card = 3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Adj x y

attribute [local instance] Classical.propDecidable

omit [DecidableEq α] in
/-- There are at most `n choose 3` triangles on `n` vertices. -/
theorem card_triangles_le [Fintype α] (Adj : α → α → Prop) :
    (Finset.univ.filter (IsTriangle Adj)).card ≤ Nat.choose (Fintype.card α) 3 := by
  classical
  have hsub : Finset.univ.filter (IsTriangle Adj) ⊆
      Finset.powersetCard 3 (Finset.univ : Finset α) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.1⟩
  calc (Finset.univ.filter (IsTriangle Adj)).card
      ≤ (Finset.powersetCard 3 (Finset.univ : Finset α)).card :=
        Finset.card_le_card hsub
    _ = Nat.choose (Fintype.card α) 3 := by
        rw [Finset.card_powersetCard, Finset.card_univ]

/-- Ruzsa--Szemerédi core: if `A ⊆ ZMod p` has no three-term progression
(`a₁ + a₂ = 2a` with `a₁, a₂, a ∈ A` forces `a₁ = a₂ = a`), then every
triangle in the tripartite graph with `X-Y` differences in `A`, `Y-Z`
differences in `A` and `X-Z` differences in `2A` has the form
`(x, x + a, x + 2a)` for a single `a ∈ A`.  Hence distinct such
triangles share no `X-Y` edge: the triangles are edge-disjoint. -/
theorem rs_triangle_form {p : ℕ} {A : Finset (ZMod p)}
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a ∈ A, a₁ + a₂ = 2 * a → a₁ = a ∧ a₂ = a)
    {x y z a₁ a₂ a : ZMod p} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha : a ∈ A)
    (hy : y = x + a₁) (hz : z = y + a₂) (hzx : z = x + 2 * a) :
    a₁ = a ∧ a₂ = a ∧ y = x + a ∧ z = x + 2 * a := by
  have hsum : a₁ + a₂ = 2 * a := by
    have h := hzx
    rw [hz, hy] at h
    have h' : x + (a₁ + a₂) = x + 2 * a := by linear_combination h
    exact add_left_cancel h'
  obtain ⟨h1, h2⟩ := hA a₁ ha₁ a₂ ha₂ a ha hsum
  exact ⟨h1, h2, by rw [hy, h1], hzx⟩

/-- The parametrisation `(x, a) ↦ (x, x + a, x + 2a)` is injective: the
first coordinate recovers `x` and the difference of the first two
recovers `a`. -/
theorem rs_parametrisation_injective {p : ℕ} {x a x' a' : ZMod p}
    (h : (x, x + a, x + 2 * a) = (x', x' + a', x' + 2 * a')) :
    x = x' ∧ a = a' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hxa, -⟩ := h
  subst hx
  exact ⟨rfl, add_left_cancel hxa⟩

/-- There are exactly `p * |A|` parametrised Ruzsa--Szemerédi triangles:
one for each `x ∈ ZMod p` and each `a ∈ A`.  On `n = 3p` vertices the
triangle density is `|A| / (27 p ^ 2)` while edge-disjointness forces
deletion density at least `|A| / (9p)`. -/
theorem rs_triangle_count {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ((Finset.univ : Finset (ZMod p)) ×ˢ A).card = p * A.card := by
  rw [Finset.card_product, Finset.card_univ, ZMod.card p]

/-- The exact density identity for the construction: with deletion
density `δ = |A| / (9p)` and triangle density `ε = |A| / (27 p ^ 2)`,
`δ ^ 2 = (|A| / 3) * ε`.  A large progression-free set therefore forces
`δ ≫ ε ^ (1/2)`, the Behrend-type lower-bound shadow. -/
theorem rs_density_identity {p A : ℕ} (hp : 0 < p) :
    ((A : ℚ) / (9 * p)) ^ 2 = (A / 3) * ((A : ℚ) / (27 * p ^ 2)) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/-- If `|A| ≤ p` the forced deletion density is at most `1 / 9` and the
triangle density at most `1 / (27p)`: both densities are small, yet
their ratio is governed by the identity above. -/
theorem rs_density_bounds {p A : ℕ} (hp : 0 < p) (hA : A ≤ p) :
    (A : ℚ) / (9 * p) ≤ 1 / 9 ∧ (A : ℚ) / (27 * p ^ 2) ≤ 1 / (27 * p) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hA' : (A : ℚ) ≤ p := by exact_mod_cast hA
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((p : ℚ) - 1), mul_pos hp' hp']

/-- Quasipolynomial scale arithmetic: `(1/2) ^ (k ^ 2)` is
`((1/2) ^ k) ^ k`, i.e. `ε ^ (log (1/ε))` at `ε = (1/2) ^ k` up to the
choice of logarithm base -- far smaller than any fixed power of `ε`,
far larger than a tower. -/
theorem quasipolynomial_scale (k : ℕ) :
    (1 / 2 : ℚ) ^ (k ^ 2) = ((1 / 2 : ℚ) ^ k) ^ k := by
  rw [← pow_mul, sq]

/-- For `0 ≤ ε ≤ 1` and `k ≥ 1`, the quasipolynomial quantity
`ε ^ (k ^ 2)` is at most `ε ^ k`. -/
theorem quasipolynomial_le {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) : ε ^ (k ^ 2) ≤ ε ^ k :=
  pow_le_pow_of_le_one h0 h1 (by nlinarith [hk])

/-- Main subcase: the deletion sandwich for pairwise disjoint families
together with the Ruzsa--Szemerédi density identity.  Explicitly
non-progress: no quasipolynomial (or any) upper bound for the triangle
removal lemma is proved. -/
theorem main_subcase [Inhabited α]
    (T : Finset (Finset α))
    (hdisj : (T : Set (Finset α)).PairwiseDisjoint id)
    (hne : ∀ S ∈ T, S.Nonempty)
    {p A : ℕ} (hp : 0 < p) :
    ((∀ H : Finset α, (∀ S ∈ T, ∃ x ∈ S, x ∈ H) → T.card ≤ H.card) ∧
      ∃ H : Finset α, (∀ S ∈ T, ∃ x ∈ S, x ∈ H) ∧ H.card ≤ T.card) ∧
      ((A : ℚ) / (9 * p)) ^ 2 = (A / 3) * ((A : ℚ) / (27 * p ^ 2)) :=
  ⟨hitting_sandwich T hdisj hne, rs_density_identity hp⟩

#print axioms card_le_card_of_pairwiseDisjoint_hitting
#print axioms exists_hitting_card_le
#print axioms hitting_sandwich
#print axioms bipartite_no_triangle
#print axioms card_triangles_le
#print axioms rs_triangle_form
#print axioms rs_parametrisation_injective
#print axioms rs_triangle_count
#print axioms rs_density_identity
#print axioms rs_density_bounds
#print axioms quasipolynomial_scale
#print axioms quasipolynomial_le
#print axioms main_subcase

end TriangleRemovalSubcases
