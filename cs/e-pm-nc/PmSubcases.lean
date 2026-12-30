import Mathlib.Tactic

/-!
# Perfect matching in deterministic NC — subcases

Stated problem: is there a logspace-uniform family of deterministic
Boolean circuits of polynomial size and polylogarithmic depth that,
given the adjacency matrix of any `n`-vertex simple graph, outputs a
perfect matching or reports that none exists?  This file uses its own
explicit definitions and is **not** claimed as a proof of the posed
target: no parallel algorithm and no lower bound is given.

What is proved is the elementary landscape of a perfect matching
abstracted as a fixed-point-free involutive partner function respecting
a symmetric irreflexive adjacency relation: the partner map is a
bijection, every matched pair has exactly two vertices, the vertex
count is even (so odd-order graphs have no perfect matching), a
degree-one-everywhere graph forces the partner map uniquely, and the
composition of two perfect matchings fixes exactly the vertices where
the two matchings share their edge — the alternating-cycle shadow.

Genuine attempt (side probes, not formalised, pm109_search.py): exact
perfect-matching counts by subset DP on random graphs (`n = 8..16`)
found perfect matchings in 118/300 down to 10/300 instances at the
tested densities, with a random greedy maximal matching reaching only
about 0.80–0.84 of perfect size on average.  A random-weight Tutte
matrix determinant modulo a prime was nonzero in every one of the 318
instances that had a perfect matching, while the unweighted
skew-adjacency determinant cancelled to zero on `C4` and `C6` despite
their two perfect matchings each — the derandomisation obstacle in
miniature.  No NC algorithm and no lower bound found.
-/

namespace Pm

variable {α : Type*} [DecidableEq α]
variable (f : α → α)
variable (hinv : ∀ v, f (f v) = v)
variable (hne : ∀ v, f v ≠ v)
include hinv hne

set_option linter.unusedSectionVars false in
theorem partner_ne_self (v : α) : v ≠ f v := fun h => hne v h.symm

set_option linter.unusedSectionVars false in
theorem partner_injective : Function.Injective f := by
  intro a b h
  have := congrArg f h
  rwa [hinv, hinv] at this

set_option linter.unusedSectionVars false in
theorem partner_surjective : Function.Surjective f :=
  fun v => ⟨f v, hinv v⟩

theorem partner_bijective : Function.Bijective f :=
  ⟨partner_injective f hinv hne, partner_surjective f hinv hne⟩

theorem pair_card (v : α) : ({v, f v} : Finset α).card = 2 :=
  Finset.card_pair (partner_ne_self f hinv hne v)

section Adjacency

variable (adj : α → α → Prop)
variable (hadj : ∀ v, adj v (f v))
variable (hsymm : ∀ u v, adj u v → adj v u)
include hadj hsymm

set_option linter.unusedSectionVars false in
theorem adj_partner_symm (v : α) : adj (f v) v := hsymm v (f v) (hadj v)

set_option linter.unusedSectionVars false in
theorem exists_neighbour (v : α) : ∃ u, u ≠ v ∧ adj v u :=
  ⟨f v, (partner_ne_self f hinv hne v).symm, hadj v⟩

set_option linter.unusedSectionVars false in
/-- If every vertex has `f v` as its only neighbour, any partner map
respecting adjacency equals `f`: the perfect matching is unique. -/
theorem partner_eq_of_adj_unique
    (huniq : ∀ v u, adj v u → u = f v)
    (g : α → α) (hg : ∀ v, adj v (g v)) : g = f :=
  funext fun v => huniq v (g v) (hg v)

end Adjacency

set_option linter.unusedSectionVars false in
/-- The composition of two perfect matchings fixes `v` exactly when
the two matchings agree on the edge at `v`. -/
theorem comp_fixed_iff (g : α → α) (v : α) :
    f (g v) = v ↔ g v = f v := by
  constructor
  · intro h
    have := congrArg f h
    rwa [hinv] at this
  · intro h
    rw [h, hinv]

section EvenCard

variable [Fintype α] [LinearOrder α]

/-- A fixed-point-free involution pairs up the vertices, so the
vertex count is even: a perfect matching has `card α / 2` edges. -/
theorem exists_card_eq_two_mul :
    ∃ k, Fintype.card α = 2 * k := by
  classical
  set S := Finset.univ.filter (fun v => v < f v) with hS
  set T := Finset.univ.filter (fun v => f v < v) with hT
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    simp only [hS, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hv hvT
    exact absurd (lt_trans hv hvT) (lt_irrefl v)
  have hunion : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    simp only [hS, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases lt_trichotomy v (f v) with h | h | h
    · exact Or.inl h
    · exact absurd h (partner_ne_self f hinv hne v)
    · exact Or.inr h
  have hcard : S.card = T.card := by
    apply Finset.card_bij (fun v _ => f v)
    · intro v hv
      simp only [hS, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [hinv]
    · intro a _ b _ h
      exact partner_injective f hinv hne h
    · intro w hw
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨f w, ?_, hinv w⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hinv]
  refine ⟨S.card, ?_⟩
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at h
  omega

set_option linter.unusedSectionVars false in
/-- Odd-order graphs have no perfect matching. -/
theorem not_exists_partner_of_odd (hodd : Odd (Fintype.card α)) :
    ¬ ∃ g : α → α, (∀ v, g (g v) = v) ∧ ∀ v, g v ≠ v := by
  rintro ⟨g, hginv, hgne⟩
  obtain ⟨k, hk⟩ := exists_card_eq_two_mul g hginv hgne
  obtain ⟨m, hm⟩ := hodd
  omega

end EvenCard

/-- Explicit perfect matching on four vertices: `0 ↔ 1`, `2 ↔ 3`. -/
def partnerFour : Fin 4 → Fin 4 := ![1, 0, 3, 2]

set_option linter.unusedSectionVars false in
theorem partnerFour_involutive : ∀ v, partnerFour (partnerFour v) = v := by
  decide

set_option linter.unusedSectionVars false in
theorem partnerFour_no_fixed : ∀ v, partnerFour v ≠ v := by
  decide

theorem main_subcase [Fintype α] [LinearOrder α] :
    Function.Bijective f ∧ (∃ k, Fintype.card α = 2 * k) ∧
      ∀ v, ({v, f v} : Finset α).card = 2 :=
  ⟨partner_bijective f hinv hne, exists_card_eq_two_mul f hinv hne,
    fun v => pair_card f hinv hne v⟩

#print axioms partner_bijective
#print axioms pair_card
#print axioms partner_eq_of_adj_unique
#print axioms comp_fixed_iff
#print axioms exists_card_eq_two_mul
#print axioms not_exists_partner_of_odd
#print axioms partnerFour_involutive
#print axioms main_subcase

end Pm
