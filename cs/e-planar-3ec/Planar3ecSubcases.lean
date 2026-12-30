import Mathlib.Tactic

/-!
# e-planar-3ec — subcases (explicitly non-progress)

Stated problem: complexity of 3-edge-colourability of planar graphs
(linear for cubic planar; open for planar graphs of maximum degree
3).  Own explicit definitions below; not claimed as a proof of the
posed target.  No algorithm, complexity bound, planarity argument or
hardness result is proved; only elementary edge-colouring shadows.

Genuine attempt (side probe, planar116_search.py, not formalised):
exact backtracking found every prism graph (3–12-gon prisms) and
every dual of a random stacked triangulation (300 instances, dual
8–24 vertices, cubic bridgeless planar) 3-edge-colourable, as Tait's
theorem predicts; the Petersen graph GP(5,2) is not
3-edge-colourable (0 colourings), while GP(5,1) has 30; random
cubic graphs were colourable in 79–80 of 80 trials at each of
n = 10, 14, 18, 22.  Disclosure: a first bridged-subcubic probe
attached pendant edges at degree-3 vertices (making degree 4) and
reported non-colourable; it was discarded and replaced by attaching
only where degree < 3, after which all instances were colourable.
No polynomial algorithm for the subcubic planar case and no hardness
gap was found.

Proved subcases, explicitly non-progress: a proper 3-edge-colouring
forces degree at most 3 at every vertex (`degree_le_three`); each
colour class is a matching, so twice its size is at most the number
of vertices (`two_mul_colour_class_le`); hence `2 * |E| ≤ 3 * |V|`
for any properly 3-edge-colourable loopless graph
(`two_mul_card_edges_le`); an edge incident to at most two other
edges can always be coloured to avoid their colours
(`exists_colour_avoiding_neighbours`, the pendant/bridge extension
step); properness restricts to edge subsets (`proper_restrict`) and
is preserved by injective relabelling (`proper_relabel`); `K₄` has
an explicit proper 3-edge-colouring (`k4_colourable`).
`main_subcase` combines the degree, counting and extension facts.
-/

namespace Planar3ec

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Vertex `v` is incident to edge `e`, where `ends e` is its pair of
endpoints. -/
def Inc (ends : E → V × V) (v : V) (e : E) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

/-- Edges `e` and `f` share an endpoint. -/
def Share (ends : E → V × V) (e f : E) : Prop :=
  ∃ v, Inc ends v e ∧ Inc ends v f

/-- A proper 3-edge-colouring: incident distinct edges differ. -/
def Proper (ends : E → V × V) (c : E → Fin 3) : Prop :=
  ∀ e f, e ≠ f → Share ends e f → c e ≠ c f

omit [Fintype V] [DecidableEq V] in
theorem degree_le_three {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) (v : V) :
    Fintype.card {e // Inc ends v e} ≤ 3 := by
  have hinj : Function.Injective (fun e : {e // Inc ends v e} => c e.1) := by
    intro e f h
    by_contra hne
    exact hc e.1 f.1 (fun hh => hne (Subtype.ext hh)) ⟨v, e.2, f.2⟩ h
  calc Fintype.card {e // Inc ends v e} ≤ Fintype.card (Fin 3) :=
        Fintype.card_le_of_injective _ hinj
    _ = 3 := by simp

omit [Fintype E] [DecidableEq E] in
theorem two_mul_colour_class_le {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset E) (col : Fin 3) (hS : ∀ e ∈ S, c e = col) :
    2 * S.card ≤ Fintype.card V := by
  classical
  have hdisj : (S : Set E).PairwiseDisjoint
      (fun e => ({(ends e).1, (ends e).2} : Finset V)) := by
    intro e he f hf hef
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hc e f hef
    · exact ⟨x, by rcases (by simpa using hx : x = (ends e).1 ∨ x = (ends e).2) with h|h <;> simp [Inc, h.symm],
          by rcases (by simpa using hx' : x = (ends f).1 ∨ x = (ends f).2) with h|h <;> simp [Inc, h.symm]⟩
    · rw [hS e he, hS f hf]
  have hcard : (S.biUnion (fun e => ({(ends e).1, (ends e).2} : Finset V))).card
      = 2 * S.card := by
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (g := fun _ => 2)
      (fun e _ => Finset.card_pair (hloop e))]
    simp [Finset.sum_const, mul_comm]
  calc 2 * S.card
      = (S.biUnion (fun e => ({(ends e).1, (ends e).2} : Finset V))).card :=
        hcard.symm
    _ ≤ Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)

omit [DecidableEq E] in
theorem two_mul_card_edges_le {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) (hloop : ∀ e, (ends e).1 ≠ (ends e).2) :
    2 * Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  have hsum : Fintype.card E
      = ∑ col : Fin 3, (Finset.univ.filter (fun e => c e = col)).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Finset.univ) (f := c) (fun e _ => Finset.mem_univ (c e))]
  have hbound : ∀ col : Fin 3,
      2 * (Finset.univ.filter (fun e => c e = col)).card ≤ Fintype.card V := by
    intro col
    exact two_mul_colour_class_le hc hloop _ col
      (fun e he => (Finset.mem_filter.mp he).2)
  calc 2 * Fintype.card E
      = ∑ col : Fin 3, 2 * (Finset.univ.filter (fun e => c e = col)).card := by
        rw [hsum, Finset.mul_sum]
    _ ≤ ∑ _col : Fin 3, Fintype.card V :=
        Finset.sum_le_sum (fun col _ => hbound col)
    _ = 3 * Fintype.card V := by simp

theorem exists_colour_avoiding {s : Finset (Fin 3)} (hs : s.card < 3) :
    ∃ col : Fin 3, col ∉ s := by
  by_contra h
  push Not at h
  have : Finset.univ ⊆ s := fun col _ => h col
  have := Finset.card_le_card this
  simp at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem exists_colour_avoiding_neighbours {ends : E → V × V}
    (c : E → Fin 3) (e₀ : E)
    (hdeg : Fintype.card {f // f ≠ e₀ ∧ Share ends e₀ f} ≤ 2) :
    ∃ col : Fin 3, ∀ f, f ≠ e₀ → Share ends e₀ f → col ≠ c f := by
  classical
  set s := Finset.univ.image
    (fun f : {f // f ≠ e₀ ∧ Share ends e₀ f} => c f.1) with hs
  have hcard : s.card < 3 := by
    calc s.card ≤ Fintype.card {f // f ≠ e₀ ∧ Share ends e₀ f} := by
          rw [hs, ← Finset.card_univ]
          exact Finset.card_image_le
      _ ≤ 2 := hdeg
      _ < 3 := by norm_num
  obtain ⟨col, hcol⟩ := exists_colour_avoiding hcard
  refine ⟨col, fun f hf hshare hEq => hcol ?_⟩
  rw [hs]
  exact Finset.mem_image.mpr
    ⟨⟨f, hf, hshare⟩, Finset.mem_univ _, hEq.symm⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem proper_restrict {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) (p : E → Prop) :
    Proper (fun e : {e // p e} => ends e.1) (fun e => c e.1) := by
  intro e f hef hshare
  exact hc e.1 f.1 (fun hh => hef (Subtype.ext hh)) hshare

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem proper_relabel {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ) :
    Proper ends (σ ∘ c) := by
  intro e f hef hshare h
  exact hc e f hef hshare (hσ h)

theorem k4_colourable :
    Proper (fun e : Fin 6 =>
      ![(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)] e)
      (fun e => ![0, 0, 1, 1, 2, 2] e) := by
  intro e f hef hshare
  fin_cases e <;> fin_cases f <;> simp_all [Share, Inc]

theorem main_subcase {ends : E → V × V} {c : E → Fin 3}
    (hc : Proper ends c) (hloop : ∀ e, (ends e).1 ≠ (ends e).2) :
    (∀ v, Fintype.card {e // Inc ends v e} ≤ 3) ∧
    2 * Fintype.card E ≤ 3 * Fintype.card V ∧
    (∀ e₀, Fintype.card {f // f ≠ e₀ ∧ Share ends e₀ f} ≤ 2 →
      ∃ col : Fin 3, ∀ f, f ≠ e₀ → Share ends e₀ f → col ≠ c f) :=
  ⟨fun v => degree_le_three hc v, two_mul_card_edges_le hc hloop,
    fun e₀ h => exists_colour_avoiding_neighbours c e₀ h⟩

#print axioms degree_le_three
#print axioms two_mul_colour_class_le
#print axioms two_mul_card_edges_le
#print axioms exists_colour_avoiding
#print axioms exists_colour_avoiding_neighbours
#print axioms proper_restrict
#print axioms proper_relabel
#print axioms k4_colourable
#print axioms main_subcase

end Planar3ec
