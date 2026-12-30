import Mathlib.Tactic

/-!
# e-det-dyn-conn — subcases (explicitly non-progress)

Stated problem: deterministic fully dynamic connectivity with
polylogarithmic worst-case update time.  Own explicit definitions
below; not claimed as a proof of the posed target.  No algorithm,
data structure, running time, or lower bound is formalised; only
elementary shadows of edge updates: reachability is monotone under
insertion, one inserted edge merges at most the two components of
its endpoints (exact characterisation), deletion only removes
reachability, and bounded-step reachability composes (the
binary-lifting / doubling shadow).

Genuine attempt (side probe, dynconn120_search.py, not
formalised): spanning-forest maintenance by replacement-edge
search on random graphs with random edge toggles.  Mean
replacement scans were `27.7 / 74.9 / 141.2 / 359.6` at
`n = 50 / 100 / 200 / 400` (about `2n` edges), maxima up to `930`;
an adversarial path graph forces scanning all `1176 / 4851 /
19701` non-tree edges inside one half before concluding a split
at `n = 100 / 200 / 400`.  Incremental union-find find depth
averaged under `1.9` at `n = 10000`, but deletions are the hard
direction.  No polylogarithmic deterministic method and no lower
bound was found.
-/

namespace DynConn

variable {α : Type*}

/-- Reachability by a walk in an adjacency relation. -/
inductive Reach (adj : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Reach adj x x
  | step {x y z : α} : adj x y → Reach adj y z → Reach adj x z

/-- Inserting the undirected edge `a—b`. -/
def insertEdge (adj : α → α → Prop) (a b : α) : α → α → Prop :=
  fun x y => adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- Reachability in at most `k` steps. -/
inductive ReachN (adj : α → α → Prop) : ℕ → α → α → Prop where
  | refl (k : ℕ) (x : α) : ReachN adj k x x
  | step {k : ℕ} {x y z : α} : adj x y → ReachN adj k y z →
      ReachN adj (k + 1) x z

theorem reach_refl (adj : α → α → Prop) (x : α) : Reach adj x x :=
  Reach.refl x

theorem reach_step {adj : α → α → Prop} {x y : α} (h : adj x y) :
    Reach adj x y :=
  Reach.step h (Reach.refl y)

theorem reach_trans {adj : α → α → Prop} {x y z : α}
    (h₁ : Reach adj x y) (h₂ : Reach adj y z) : Reach adj x z := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact Reach.step h (ih h₂)

theorem reach_symm {adj : α → α → Prop}
    (hsymm : ∀ x y, adj x y → adj y x) {x y : α}
    (h : Reach adj x y) : Reach adj y x := by
  induction h with
  | refl _ => exact Reach.refl _
  | step h _ ih => exact reach_trans ih (reach_step (hsymm _ _ h))

/-- Adding edges never destroys reachability (insertion is safe
for existing connectivity answers). -/
theorem reach_mono {adj adj' : α → α → Prop}
    (hle : ∀ x y, adj x y → adj' x y) {x y : α}
    (h : Reach adj x y) : Reach adj' x y := by
  induction h with
  | refl _ => exact Reach.refl _
  | step h _ ih => exact Reach.step (hle _ _ h) ih

/-- Deleting edges never creates reachability. -/
theorem reach_of_delete {adj adj' : α → α → Prop}
    (hle : ∀ x y, adj' x y → adj x y) {x y : α}
    (h : Reach adj' x y) : Reach adj x y :=
  reach_mono hle h

theorem insertEdge_mono (adj : α → α → Prop) (a b : α) :
    ∀ x y, adj x y → insertEdge adj a b x y :=
  fun _ _ h => Or.inl h

theorem reach_insertEdge {adj : α → α → Prop} {a b x y : α}
    (h : Reach adj x y) : Reach (insertEdge adj a b) x y :=
  reach_mono (insertEdge_mono adj a b) h

/-- The inserted edge itself connects its endpoints. -/
theorem reach_insertEdge_self (adj : α → α → Prop) (a b : α) :
    Reach (insertEdge adj a b) a b :=
  reach_step (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Exact effect of one insertion: any new reachability goes
through the inserted edge, so it merges at most the two old
components of `a` and `b`. -/
theorem reach_insertEdge_iff {adj : α → α → Prop} {a b x y : α} :
    Reach (insertEdge adj a b) x y ↔
      Reach adj x y ∨ (Reach adj x a ∧ Reach adj b y) ∨
        (Reach adj x b ∧ Reach adj a y) := by
  constructor
  · intro h
    induction h with
    | refl _ => exact Or.inl (Reach.refl _)
    | @step x z y hedge _ ih =>
      rcases hedge with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (Reach.step hadj h)
        · exact Or.inr (Or.inl ⟨Reach.step hadj h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨Reach.step hadj h₁, h₂⟩)
      · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inr (Or.inl ⟨Reach.refl _, h⟩)
        · exact Or.inr (Or.inl ⟨Reach.refl _, h₂⟩)
        · exact Or.inl h₂
      · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inr (Or.inr ⟨Reach.refl _, h⟩)
        · exact Or.inl h₂
        · exact Or.inr (Or.inr ⟨Reach.refl _, h₂⟩)
  · rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact reach_insertEdge h
    · exact reach_trans (reach_insertEdge h₁)
        (reach_trans (reach_insertEdge_self adj a b)
          (reach_insertEdge h₂))
    · exact reach_trans (reach_insertEdge h₁)
        (reach_trans (reach_step (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          (reach_insertEdge h₂))

/-- If `a` and `b` were already connected, inserting `a—b`
changes no reachability answer at all. -/
theorem reach_insertEdge_of_reach {adj : α → α → Prop} {a b x y : α}
    (hsymm : ∀ u v, adj u v → adj v u) (hab : Reach adj a b) :
    Reach (insertEdge adj a b) x y ↔ Reach adj x y := by
  rw [reach_insertEdge_iff]
  constructor
  · rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h
    · exact reach_trans (reach_trans h₁ hab) h₂
    · exact reach_trans (reach_trans h₁ (reach_symm hsymm hab)) h₂
  · intro h; exact Or.inl h

/-- A vertex reaching `a` before insertion reaches `b` after. -/
theorem reach_insertEdge_of_reach_left {adj : α → α → Prop}
    {a b x : α} (h : Reach adj x a) :
    Reach (insertEdge adj a b) x b :=
  reach_trans (reach_insertEdge h) (reach_insertEdge_self adj a b)

theorem reachN_mono {adj : α → α → Prop} {k l : ℕ} (hkl : k ≤ l)
    {x y : α} (h : ReachN adj k x y) : ReachN adj l x y := by
  induction h generalizing l with
  | refl _ x => exact ReachN.refl l x
  | @step k x z y hedge _ ih =>
    cases l with
    | zero => omega
    | succ l =>
      exact ReachN.step hedge (ih (by omega))

/-- Bounded-step reachability composes: budgets add.  This is
the doubling shadow behind binary lifting. -/
theorem reachN_trans {adj : α → α → Prop} {k l : ℕ} {x y z : α}
    (h₁ : ReachN adj k x y) (h₂ : ReachN adj l y z) :
    ReachN adj (k + l) x z := by
  induction h₁ with
  | refl k x => exact reachN_mono (Nat.le_add_left l k) h₂
  | @step k x w y hedge _ ih =>
    have hstep := ReachN.step hedge (ih h₂)
    rwa [show k + 1 + l = k + l + 1 from by omega]

/-- Doubling: two `2^k`-step walks compose to a `2^(k+1)`-step
walk. -/
theorem reachN_double {adj : α → α → Prop} {k : ℕ} {x y z : α}
    (h₁ : ReachN adj (2 ^ k) x y) (h₂ : ReachN adj (2 ^ k) y z) :
    ReachN adj (2 ^ (k + 1)) x z := by
  have h := reachN_trans h₁ h₂
  rwa [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k from by
    rw [pow_succ]; omega]

theorem reach_of_reachN {adj : α → α → Prop} {k : ℕ} {x y : α}
    (h : ReachN adj k x y) : Reach adj x y := by
  induction h with
  | refl _ x => exact Reach.refl x
  | step hedge _ ih => exact Reach.step hedge ih

theorem exists_reachN_of_reach {adj : α → α → Prop} {x y : α}
    (h : Reach adj x y) : ∃ k, ReachN adj k x y := by
  induction h with
  | refl x => exact ⟨0, ReachN.refl 0 x⟩
  | step hedge _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, ReachN.step hedge hk⟩

/-- Insertion preserves bounded-step reachability with the same
budget. -/
theorem reachN_insertEdge {adj : α → α → Prop} {a b : α} {k : ℕ}
    {x y : α} (h : ReachN adj k x y) :
    ReachN (insertEdge adj a b) k x y := by
  induction h with
  | refl k x => exact ReachN.refl k x
  | step hedge _ ih => exact ReachN.step (Or.inl hedge) ih

theorem main_subcase {adj : α → α → Prop} {a b x y : α}
    (hsymm : ∀ u v, adj u v → adj v u) :
    Reach (insertEdge adj a b) a b ∧
      (Reach (insertEdge adj a b) x y ↔
        Reach adj x y ∨ (Reach adj x a ∧ Reach adj b y) ∨
          (Reach adj x b ∧ Reach adj a y)) ∧
      (Reach adj a b →
        (Reach (insertEdge adj a b) x y ↔ Reach adj x y)) ∧
      (∀ k l : ℕ, ∀ u v w : α,
        ReachN adj k u v → ReachN adj l v w →
          ReachN adj (k + l) u w) :=
  ⟨reach_insertEdge_self adj a b, reach_insertEdge_iff,
    fun hab => reach_insertEdge_of_reach hsymm hab,
    fun _ _ _ _ _ h₁ h₂ => reachN_trans h₁ h₂⟩

#print axioms reach_refl
#print axioms reach_step
#print axioms reach_trans
#print axioms reach_symm
#print axioms reach_mono
#print axioms reach_of_delete
#print axioms reach_insertEdge
#print axioms reach_insertEdge_self
#print axioms reach_insertEdge_iff
#print axioms reach_insertEdge_of_reach
#print axioms reach_insertEdge_of_reach_left
#print axioms reachN_mono
#print axioms reachN_trans
#print axioms reachN_double
#print axioms reach_of_reachN
#print axioms exists_reachN_of_reach
#print axioms reachN_insertEdge
#print axioms main_subcase

end DynConn
