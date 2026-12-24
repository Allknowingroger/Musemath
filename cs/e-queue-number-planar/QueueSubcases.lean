import Mathlib.Tactic

/-!
# e-queue-number-planar — subcases (explicitly non-progress)

The posed target is an upper bound below 33 for the queue
number of planar graphs (known: some planar graph needs 4
queues, every planar graph has at most 33).  Nothing here
touches planarity or that bound.

This file uses its own explicit definitions below (vertices
ordered `0, …, n-1`, edges as pairs `(a, b)` with `a < b`) and
is **not** claimed as a proof of the posed target.

Genuine attempt (side probe, not formalised; see the evidence
README): exact queue numbers over all vertex orders by
nesting-graph colouring search — octahedron 2, cube 2,
wheel on 7 vertices 2, `K₅` 2, `K₆` 3; Petersen identity
order 2.  No route to a general planar bound was found.

Proved here, explicitly non-progress:
* every graph on `n` ordered vertices has a queue layout
  with `n / 2` queues (`queueAssign_half`), assigning edge
  `(a, b)` to queue `min a (n - 1 - b)`;
* strictly nested edges must lie in distinct queues
  (`nested_ne_of_queueAssign`);
* a nested matching of `k` edges forces any queue layout
  to use at least `k` queues (`nestedMatching_le`);
* combined form (`main_subcase`).
-/

namespace QueueSubcases

/-- Strict nesting of two ordered edges. -/
def Nested (e f : ℕ × ℕ) : Prop :=
  (e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) ∨
  (f.1 < e.1 ∧ e.1 < e.2 ∧ e.2 < f.2)

/-- A queue assignment for the edge set `E` using queues
`0, …, k-1`: no queue contains two strictly nested edges. -/
def QueueAssign (E : Set (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ q : ℕ × ℕ → ℕ,
    (∀ e ∈ E, q e < k) ∧
    ∀ e ∈ E, ∀ f ∈ E, q e = q f → ¬ Nested e f

/-- Every graph on `n` ordered vertices has a queue layout
with `n / 2` queues. -/
theorem queueAssign_half (n : ℕ) (E : Set (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    QueueAssign E (n / 2) := by
  refine ⟨fun e => min e.1 (n - 1 - e.2), ?_, ?_⟩
  · intro e he
    obtain ⟨h1, h2⟩ := hE e he
    show min e.1 (n - 1 - e.2) < n / 2
    omega
  · intro e he f hf hq hnest
    obtain ⟨he1, he2⟩ := hE e he
    obtain ⟨hf1, hf2⟩ := hE f hf
    have hq' : min e.1 (n - 1 - e.2) = min f.1 (n - 1 - f.2) := hq
    rcases hnest with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Strictly nested edges lie in distinct queues. -/
theorem nested_ne_of_queueAssign {E : Set (ℕ × ℕ)} {k : ℕ}
    (_h : QueueAssign E k) {e f : ℕ × ℕ}
    (he : e ∈ E) (hf : f ∈ E) (hn : Nested e f) :
    ∀ q : ℕ × ℕ → ℕ,
      (∀ x ∈ E, q x < k) →
      (∀ x ∈ E, ∀ y ∈ E, q x = q y → ¬ Nested x y) →
      q e ≠ q f := by
  intro q _ hq heq
  exact hq e he f hf heq hn

/-- A nested matching of `k` edges `(i, 2k-1-i)` forces at
least `k` queues in any layout of an edge set containing it. -/
theorem nestedMatching_le {E : Set (ℕ × ℕ)} {k m : ℕ}
    (hmem : ∀ i < k, (i, 2 * k - 1 - i) ∈ E)
    (q : ℕ × ℕ → ℕ)
    (hlt : ∀ e ∈ E, q e < m)
    (hno : ∀ e ∈ E, ∀ f ∈ E, q e = q f → ¬ Nested e f) :
    k ≤ m := by
  classical
  -- The queue of the `i`-th nested edge, as a map `Fin k → Fin m`.
  let g : Fin k → Fin m := fun i =>
    ⟨q (i.1, 2 * k - 1 - i.1), hlt _ (hmem i.1 i.2)⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hq : q (i.1, 2 * k - 1 - i.1) = q (j.1, 2 * k - 1 - j.1) :=
      congrArg Fin.val hij
    have hnest : Nested (i.1, 2 * k - 1 - i.1) (j.1, 2 * k - 1 - j.1) := by
      have hi := i.2
      have hj := j.2
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      unfold Nested
      omega
    exact hno _ (hmem i.1 i.2) _ (hmem j.1 j.2) hq hnest
  have := Fintype.card_le_of_injective g hg
  simpa using this

/-- Combined subcase: an `n`-vertex graph has an `n / 2`-queue
layout, and a nested `k`-matching forces `k` queues. -/
theorem main_subcase (n k : ℕ) (E : Set (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    (hmem : ∀ i < k, (i, 2 * k - 1 - i) ∈ E) :
    QueueAssign E (n / 2) ∧
    ∀ m : ℕ, QueueAssign E m → k ≤ m := by
  refine ⟨queueAssign_half n E hE, ?_⟩
  intro m hm
  obtain ⟨q, hlt, hno⟩ := hm
  exact nestedMatching_le hmem q hlt hno

end QueueSubcases

#print axioms QueueSubcases.queueAssign_half
#print axioms QueueSubcases.nested_ne_of_queueAssign
#print axioms QueueSubcases.nestedMatching_le
#print axioms QueueSubcases.main_subcase
