import Mathlib.Tactic

/-!
# e-rect-delaunay-chromatic — subcases (explicitly non-progress)

Stated problem (title): chromatic number of rectangle Delaunay
graphs, between `exp(Ω(√log n))` and `exp(O(log n / log log n))`
(catalogue window).  Own explicit definitions below; not claimed
as a proof of the posed target.  No Delaunay adjacency, lower-bound
family, or colouring algorithm is formalised; only elementary
shadows: axis-aligned rectangles that pairwise intersect have a
common point (Helly property in each coordinate), a clique forces
that many colours, colour classes are independent, and counting
bounds from colour-class size.

Genuine attempt (side probe, rect132_search.py, not formalised):
random rectangle-intersection graphs (n = 10/14/18) had exact
chromatic number equal to clique number in the sampled means
(e.g. mean χ = mean ω = 3.87, max 6, at n = 18, scale 0.4);
interval graphs satisfied χ = ω in 200/200 trials.  No lower-bound
family and no improved colouring found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
1 open review issue whose title claims a stronger lower bound was
public with a Lean proof on 2026-12-13 (title only seen, disclosed,
no body read, nothing used), all-GitHub exact-ID 0, exact-title 0,
repositories 0; code 10 hits path/repo only (upstream statement
path, dossier/data/atlas mirrors), no `proofs/` path.
Review-crowded at exact-ID level, no proof on main by path
metadata; Musemath-only regardless.  Nothing upstream.
-/

namespace RectDelaunaySubcases

/-- An axis-aligned rectangle, by its coordinate ranges. -/
structure Rect where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  hx : x₁ ≤ x₂
  hy : y₁ ≤ y₂

/-- Two rectangles intersect (share at least a boundary point). -/
def Inter (R S : Rect) : Prop :=
  R.x₁ ≤ S.x₂ ∧ S.x₁ ≤ R.x₂ ∧ R.y₁ ≤ S.y₂ ∧ S.y₁ ≤ R.y₂

theorem inter_symm {R S : Rect} (h : Inter R S) : Inter S R :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem inter_self (R : Rect) : Inter R R :=
  ⟨R.hx, R.hx, R.hy, R.hy⟩

/-- Helly property for axis-aligned rectangles: a nonempty finite
family of pairwise intersecting rectangles has a common point. -/
theorem exists_common_of_pairwise {s : Finset Rect} (hs : s.Nonempty)
    (hpair : ∀ R ∈ s, ∀ S ∈ s, Inter R S) :
    ∃ p : ℝ × ℝ, ∀ R ∈ s, R.x₁ ≤ p.1 ∧ p.1 ≤ R.x₂ ∧ R.y₁ ≤ p.2 ∧ p.2 ≤ R.y₂ := by
  obtain ⟨A, hA, hAmax⟩ := s.exists_max_image Rect.x₁ hs
  obtain ⟨B, hB, hBmin⟩ := s.exists_min_image Rect.x₂ hs
  obtain ⟨C, hC, hCmax⟩ := s.exists_max_image Rect.y₁ hs
  obtain ⟨D, hD, hDmin⟩ := s.exists_min_image Rect.y₂ hs
  have hx : A.x₁ ≤ B.x₂ := (hpair A hA B hB).1
  have hy : C.y₁ ≤ D.y₂ := (hpair C hC D hD).2.2.1
  refine ⟨(A.x₁, C.y₁), fun R hR => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hAmax R hR
  · exact le_trans hx (hBmin R hR)
  · exact hCmax R hR
  · exact le_trans hy (hDmin R hR)

/-- A proper colouring for an adjacency relation. -/
def Proper {V C : Type*} (adj : V → V → Prop) (colour : V → C) : Prop :=
  ∀ u v, adj u v → colour u ≠ colour v

theorem proper_relabel {V C D : Type*} {adj : V → V → Prop}
    {colour : V → C} (h : Proper adj colour) {f : C → D}
    (hf : Function.Injective f) : Proper adj (f ∘ colour) :=
  fun u v huv hEq => h u v huv (hf hEq)

/-- Colour classes of a proper colouring are independent. -/
theorem independent_fibre {V C : Type*} {adj : V → V → Prop}
    {colour : V → C} (h : Proper adj colour) (c : C) :
    ∀ u ∈ colour ⁻¹' {c}, ∀ v ∈ colour ⁻¹' {c}, ¬ adj u v := by
  intro u hu v hv hadj
  exact h u v hadj (by rw [hu, hv])

/-- A clique forces that many distinct colours: colouring is
injective on a pairwise-adjacent set. -/
theorem clique_injOn {V C : Type*} {adj : V → V → Prop}
    {colour : V → C} (h : Proper adj colour) {s : Finset V}
    (hclique : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v) :
    Set.InjOn colour s := by
  intro u hu v hv hEq
  by_contra hne
  exact h u v (hclique u hu v hv hne) hEq

theorem card_clique_le {V C : Type*} [Fintype C] {adj : V → V → Prop}
    {colour : V → C} (h : Proper adj colour) {s : Finset V}
    (hclique : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → adj u v) :
    s.card ≤ Fintype.card C := by
  have h1 : s.card ≤ (Finset.univ : Finset C).card :=
    Finset.card_le_card_of_injOn colour (fun u _ => Finset.mem_univ _)
      (clique_injOn h hclique)
  simpa using h1

/-- If every colour class has at most `a` vertices, then
`n ≤ |C| * a`. -/
theorem card_le_mul_of_proper {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] {colour : V → C} {a : ℕ}
    (hfibre : ∀ c : C, (Finset.univ.filter (fun v => colour v = c)).card ≤ a) :
    Fintype.card V ≤ Fintype.card C * a := by
  have hsum : (Finset.univ : Finset V).card
      = ∑ c : C, (Finset.univ.filter (fun v => colour v = c)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := colour)
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset C))
      (fun v _ => Finset.mem_univ (colour v))
  calc Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ = ∑ c : C, (Finset.univ.filter (fun v => colour v = c)).card := hsum
    _ ≤ ∑ _c : C, a := Finset.sum_le_sum fun c _ => hfibre c
    _ = Fintype.card C * a := by simp [Finset.sum_const, mul_comm]

/-- `n` colours always suffice (colour each vertex distinctly),
provided adjacency is irreflexive. -/
theorem proper_id {V : Type*} {adj : V → V → Prop}
    (hirr : ∀ v, ¬ adj v v) : Proper adj id := by
  intro u v huv hEq
  have : u = v := hEq
  subst this
  exact hirr u huv

/-- A vertex whose neighbours use fewer than `k` colours can be
coloured from `Fin k` avoiding them (greedy extension step). -/
theorem exists_colour_avoiding {V : Type*} {k : ℕ} (colour : V → Fin k)
    {N : Finset V} (hN : (N.image colour).card < k) :
    ∃ c : Fin k, ∀ v ∈ N, colour v ≠ c := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ N.image colour := by
    intro c _
    obtain ⟨v, hv, hvc⟩ := hcon c
    exact Finset.mem_image.mpr ⟨v, hv, hvc⟩
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- Rectangle-intersection adjacency is symmetric and reflexive,
so a proper colouring of it is a colouring in the usual sense
only after removing self-loops; distinct intersecting rectangles
must differ. -/
theorem proper_inter_ne {colour : Rect → ℕ}
    (h : ∀ R S, R ≠ S → Inter R S → colour R ≠ colour S)
    {R S : Rect} (hne : R ≠ S) (hI : Inter R S) :
    colour R ≠ colour S ∧ colour S ≠ colour R :=
  ⟨h R S hne hI, h S R (Ne.symm hne) (inter_symm hI)⟩

theorem main_subcase :
    (∀ R : Rect, Inter R R) ∧
    (∀ {s : Finset Rect}, s.Nonempty →
      (∀ R ∈ s, ∀ S ∈ s, Inter R S) →
      ∃ p : ℝ × ℝ, ∀ R ∈ s,
        R.x₁ ≤ p.1 ∧ p.1 ≤ R.x₂ ∧ R.y₁ ≤ p.2 ∧ p.2 ≤ R.y₂) ∧
    (∀ {V : Type*} {adj : V → V → Prop}, (∀ v, ¬ adj v v) →
      Proper adj id) := by
  exact ⟨inter_self, fun hs hp => exists_common_of_pairwise hs hp,
    fun hirr => proper_id hirr⟩

#print axioms inter_symm
#print axioms exists_common_of_pairwise
#print axioms proper_relabel
#print axioms independent_fibre
#print axioms clique_injOn
#print axioms card_clique_le
#print axioms card_le_mul_of_proper
#print axioms proper_id
#print axioms exists_colour_avoiding
#print axioms proper_inter_ne
#print axioms main_subcase

end RectDelaunaySubcases
