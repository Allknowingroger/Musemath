import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# e-incr-topo — non-progress subcases (entry 544)

Own explicit definitions.  Whether incremental topological
ordering (edge insertions into a DAG, maintaining a
topological order) can be done in near-linear total time is
untouched; no incremental algorithm and no total-time lower
bound is proved here.  Catalogue known: `Õ(m^{4/3})`
randomised and `O(m^{3/2})` deterministic total time, and
`m^{1+o(1)}` for cycle detection only.

Proved, for a position function `pos : V → ℕ` respecting
every edge of a directed graph (`TopoOrder`): there are no
self-loops or directed 2-cycles; positions strictly increase
along any directed path and hence reachability is
antisymmetric; inserting a forward edge (`pos u < pos v`)
preserves the order, while inserting `u → v` when `v`
already reaches `u` makes a topological order impossible
(the cycle-detection obstruction); the affected region of a
backward insertion is contained in the position interval
`[pos v, pos u]` and is empty for a forward insertion; a
finite nonempty graph with a topological order has a source
and a sink; distinct vertices in an interval of positions
number at most the interval length plus one; swapping two
positions keeps positions distinct; and the scale arithmetic
`m ≤ m^2 ≤ m^3` for `m ≥ 1`.
-/

namespace IncrTopoSubcases

variable {V : Type*}

/-- A topological order, as a position function respecting
every edge. -/
def TopoOrder (edge : V → V → Prop) (pos : V → ℕ) : Prop :=
  ∀ u v, edge u v → pos u < pos v

/-- Reachability by a directed path (possibly empty). -/
inductive Reach (edge : V → V → Prop) : V → V → Prop
  | refl (u : V) : Reach edge u u
  | step {u v w : V} : edge u v → Reach edge v w → Reach edge u w

theorem no_self_loop {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) (u : V) : ¬ edge u u :=
  fun he => lt_irrefl _ (h u u he)

theorem no_two_cycle {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v : V}
    (h1 : edge u v) (h2 : edge v u) : False :=
  absurd (lt_trans (h u v h1) (h v u h2)) (lt_irrefl _)

theorem pos_le_of_reach {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v : V} (hr : Reach edge u v) :
    pos u ≤ pos v := by
  induction hr with
  | refl u => exact le_rfl
  | step he _ ih => exact le_of_lt (lt_of_lt_of_le (h _ _ he) ih)

theorem pos_lt_of_edge_reach {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v w : V}
    (he : edge u v) (hr : Reach edge v w) : pos u < pos w :=
  lt_of_lt_of_le (h u v he) (pos_le_of_reach h hr)

theorem reach_antisymm {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) (hpos : Function.Injective pos)
    {u v : V} (h1 : Reach edge u v) (h2 : Reach edge v u) :
    u = v :=
  hpos (le_antisymm (pos_le_of_reach h h1) (pos_le_of_reach h h2))

/-- Inserting a forward edge preserves a topological order:
the free case of incremental maintenance. -/
theorem topo_insert_forward {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v : V} (huv : pos u < pos v) :
    TopoOrder (fun a b => edge a b ∨ (a = u ∧ b = v)) pos := by
  intro a b hab
  rcases hab with he | ⟨rfl, rfl⟩
  · exact h a b he
  · exact huv

/-- Inserting `u → v` when `v` already reaches `u` creates a
cycle: no position function respects the new graph. -/
theorem no_topo_of_reach_insert {edge : V → V → Prop}
    {u v : V} (hr : Reach edge v u) (_huv : u ≠ v) :
    ¬ ∃ pos, TopoOrder (fun a b => edge a b ∨ (a = u ∧ b = v)) pos := by
  rintro ⟨pos, h⟩
  have hold : TopoOrder edge pos := fun a b he => h a b (Or.inl he)
  have hnew : pos u < pos v := h u v (Or.inr ⟨rfl, rfl⟩)
  have hle : pos v ≤ pos u := pos_le_of_reach hold hr
  exact absurd (lt_of_lt_of_le hnew hle) (lt_irrefl _)

/-- The affected region of inserting `u → v`: vertices
reachable from `v` whose position is at most `pos u`. -/
def Affected (edge : V → V → Prop) (pos : V → ℕ) (u v w : V) : Prop :=
  Reach edge v w ∧ pos w ≤ pos u

theorem affected_pos_window {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v w : V}
    (hw : Affected edge pos u v w) : pos v ≤ pos w ∧ pos w ≤ pos u :=
  ⟨pos_le_of_reach h hw.1, hw.2⟩

theorem affected_empty_of_forward {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v w : V} (huv : pos u < pos v) :
    ¬ Affected edge pos u v w := by
  intro hw
  have := affected_pos_window h hw
  omega

theorem mem_affected_of_reach_le {edge : V → V → Prop} {pos : V → ℕ}
    {u v w : V} (hr : Reach edge v w) (hle : pos w ≤ pos u) :
    Affected edge pos u v w :=
  ⟨hr, hle⟩

/-- A finite nonempty graph with a topological order has a
source: a vertex of minimum position has no incoming edge. -/
theorem exists_source [Fintype V] [Nonempty V]
    {edge : V → V → Prop} {pos : V → ℕ} (h : TopoOrder edge pos) :
    ∃ s, ∀ u, ¬ edge u s := by
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ pos
    Finset.univ_nonempty
  exact ⟨s, fun u hu => absurd (h u s hu)
    (not_lt.mpr (hs u (Finset.mem_univ u)))⟩

/-- Dually, a vertex of maximum position is a sink. -/
theorem exists_sink [Fintype V] [Nonempty V]
    {edge : V → V → Prop} {pos : V → ℕ} (h : TopoOrder edge pos) :
    ∃ t, ∀ v, ¬ edge t v := by
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ pos
    Finset.univ_nonempty
  exact ⟨t, fun v hv => absurd (h t v hv)
    (not_lt.mpr (ht v (Finset.mem_univ v)))⟩

/-- Distinct positions inside an interval: a set of vertices
with pairwise distinct positions in `[a, b]` has at most
`b - a + 1` elements.  This bounds any affected region. -/
theorem card_le_interval [Fintype V] {pos : V → ℕ}
    (hpos : Function.Injective pos) (s : Finset V) {a b : ℕ}
    (hs : ∀ w ∈ s, a ≤ pos w ∧ pos w ≤ b) :
    s.card ≤ b - a + 1 := by
  have hsub : s.image pos ⊆ Finset.Icc a b := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [Finset.mem_Icc]
    exact hs w hw
  have hcard : (s.image pos).card = s.card :=
    Finset.card_image_of_injective s hpos
  have := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at this
  omega

/-- Swapping the positions of two vertices (one reorder
step) keeps positions pairwise distinct. -/
theorem injective_swap_pos [DecidableEq V] {pos : V → ℕ}
    (hpos : Function.Injective pos) (u v : V) :
    Function.Injective
      (Function.update (Function.update pos u (pos v)) v (pos u)) := by
  have heq : Function.update (Function.update pos u (pos v)) v (pos u)
      = pos ∘ Equiv.swap u v := by
    funext x
    by_cases huv : u = v
    · subst huv
      by_cases hx : x = u
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    · by_cases hx : x = u
      · subst hx
        rw [Function.update_of_ne huv, Function.update_self]
        simp [Equiv.swap_apply_left]
      · by_cases hx2 : x = v
        · subst hx2
          rw [Function.update_self]
          simp [Equiv.swap_apply_right]
        · rw [Function.update_of_ne hx2, Function.update_of_ne hx]
          simp [Equiv.swap_apply_of_ne_of_ne hx hx2]
  rw [heq]
  exact hpos.comp (Equiv.injective _)

theorem scale_window {m : ℕ} (hm : 1 ≤ m) : m ≤ m ^ 2 ∧ m ^ 2 ≤ m ^ 3 := by
  constructor <;> nlinarith [sq_nonneg (m : ℤ)]

theorem main_subcase [Fintype V] [Nonempty V]
    {edge : V → V → Prop} {pos : V → ℕ}
    (h : TopoOrder edge pos) {u v : V} (huv : pos u < pos v) :
    TopoOrder (fun a b => edge a b ∨ (a = u ∧ b = v)) pos ∧
    (∃ s, ∀ w, ¬ edge w s) ∧ (∀ w, ¬ Affected edge pos u v w) :=
  ⟨topo_insert_forward h huv, exists_source h,
    fun _w => affected_empty_of_forward h huv⟩

#print axioms no_self_loop
#print axioms no_two_cycle
#print axioms pos_le_of_reach
#print axioms pos_lt_of_edge_reach
#print axioms reach_antisymm
#print axioms topo_insert_forward
#print axioms no_topo_of_reach_insert
#print axioms affected_pos_window
#print axioms affected_empty_of_forward
#print axioms mem_affected_of_reach_le
#print axioms exists_source
#print axioms exists_sink
#print axioms card_le_interval
#print axioms injective_swap_pos
#print axioms scale_window
#print axioms main_subcase

end IncrTopoSubcases
