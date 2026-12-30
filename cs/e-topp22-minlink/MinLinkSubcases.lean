import Mathlib.Tactic

/-!
Non-progress subcases for `e-topp22-minlink`, under own explicit
definitions.  The posed question -- a subquadratic-time algorithm
for minimum-link paths among polygonal obstacles with `n` vertices
in total (catalogue known `O(n ^ 2 * α ^ 2 (n) * log n)`, and
3SUM-hard) -- is untouched.  No algorithm, running-time bound or
lower bound is proved.  What is proved is only the elementary
calculus of link paths around an obstacle set: a clear segment is
a one-link path, paths concatenate with link counts adding, paths
reverse, enlarging the obstacle set can only destroy paths, a
blocked direct segment forces at least two links, a clear shortcut
never needs more links than a detour, with no obstacles one link
always suffices, no positive-link path starts inside the obstacle
set, and the visibility pairs among `n` vertices number at most
`n ^ 2`.
-/

namespace MinLinkSubcases

open Finset

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- A segment is clear of an obstacle set when it does not meet it. -/
def Clear (O : Set Pt) (s t : Pt) : Prop :=
  Disjoint (segment ℝ s t) O

/-- A link path from `s` to `t` with `k` links avoiding `O`,
built one clear segment at a time. -/
inductive LinkPath (O : Set Pt) : Pt → Pt → ℕ → Prop
  | refl (s : Pt) : LinkPath O s s 0
  | direct {s t : Pt} : Clear O s t → LinkPath O s t 1
  | step {s x t : Pt} {k : ℕ} :
      LinkPath O s x k → Clear O x t → LinkPath O s t (k + 1)

theorem clear_symm {O : Set Pt} {s t : Pt} (h : Clear O s t) :
    Clear O t s := by
  show Disjoint (segment ℝ t s) O
  rw [segment_symm]
  exact h

theorem clear_self {O : Set Pt} {s : Pt} (hs : s ∉ O) :
    Clear O s s := by
  rw [Clear, segment_same]
  exact Set.disjoint_singleton_left.mpr hs

/-- Paths concatenate, with link counts adding. -/
theorem path_trans {O : Set Pt} {s x t : Pt} {a b : ℕ}
    (h₁ : LinkPath O s x a) (h₂ : LinkPath O x t b) :
    LinkPath O s t (a + b) := by
  induction h₂ with
  | refl => simpa using h₁
  | direct h =>
      have := h₁.step h
      simpa using this
  | step _ h ih =>
      simpa [add_assoc] using ih.step h

/-- Paths reverse with the same number of links. -/
theorem path_symm {O : Set Pt} {s t : Pt} {k : ℕ}
    (h : LinkPath O s t k) : LinkPath O t s k := by
  induction h with
  | refl => exact LinkPath.refl _
  | direct h => exact LinkPath.direct (clear_symm h)
  | step _ h ih =>
      have := path_trans (LinkPath.direct (clear_symm h)) ih
      simpa [add_comm] using this

/-- Enlarging the obstacle set can only destroy paths: a path
avoiding the larger set avoids the smaller one. -/
theorem path_mono_obstacle {O O' : Set Pt} (hOO : O ⊆ O')
    {s t : Pt} {k : ℕ} (h : LinkPath O' s t k) :
    LinkPath O s t k := by
  induction h with
  | refl => exact LinkPath.refl _
  | direct h =>
      exact LinkPath.direct (h.mono_right hOO)
  | step _ h ih => exact ih.step (h.mono_right hOO)

/-- A clear intermediate point gives a two-link path. -/
theorem path_two_of_clear {O : Set Pt} {s x t : Pt}
    (h₁ : Clear O s x) (h₂ : Clear O x t) :
    LinkPath O s t 2 :=
  (LinkPath.direct h₁).step h₂

/-- If the direct segment is blocked and `s ≠ t`, every link path
has at least two links. -/
theorem two_le_of_blocked {O : Set Pt} {s t : Pt} (hst : s ≠ t)
    (hblock : ¬ Clear O s t) {k : ℕ} (h : LinkPath O s t k) :
    2 ≤ k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · cases h
      exact absurd rfl hst
    · cases h with
      | direct hclear => exact absurd hclear hblock
      | step hpath hclear =>
          cases hpath
          exact absurd hclear hblock
  · exact hk

/-- A clear shortcut needs no more links than any detour through
an intermediate point with at least one link in total. -/
theorem shortcut_le {O : Set Pt} {s x t : Pt} {a b : ℕ}
    (_h₁ : LinkPath O s x a) (_h₂ : LinkPath O x t b)
    (hclear : Clear O s t) (hab : 1 ≤ a + b) :
    ∃ k, LinkPath O s t k ∧ k ≤ a + b :=
  ⟨1, LinkPath.direct hclear, hab⟩

/-- With no obstacles, one link always suffices. -/
theorem path_one_empty (s t : Pt) :
    LinkPath (∅ : Set Pt) s t 1 :=
  LinkPath.direct (Set.disjoint_empty _)

/-- With no obstacles and distinct endpoints, one link is also
necessary: the minimum is exactly one. -/
theorem min_one_empty {s t : Pt} (hst : s ≠ t) :
    LinkPath (∅ : Set Pt) s t 1 ∧
      ∀ k, LinkPath (∅ : Set Pt) s t k → 1 ≤ k := by
  refine ⟨path_one_empty s t, fun k h => ?_⟩
  rcases k with _ | k
  · cases h
    exact absurd rfl hst
  · omega

/-- No positive-link path starts inside the obstacle set: its
first segment already contains the start point. -/
theorem start_not_mem_of_pos {O : Set Pt} {s t : Pt} {k : ℕ}
    (h : LinkPath O s t k) (hk : 1 ≤ k) : s ∉ O := by
  induction h with
  | refl => omega
  | direct h =>
      intro hs
      exact Set.disjoint_left.mp h (left_mem_segment ℝ _ _) hs
  | @step x t k hpath hclear ih =>
      by_cases hk0 : k = 0
      · subst hk0
        cases hpath
        intro hs
        exact Set.disjoint_left.mp hclear (left_mem_segment ℝ _ _) hs
      · exact ih (Nat.one_le_iff_ne_zero.mpr hk0)

/-- Likewise no positive-link path ends inside the obstacle set. -/
theorem end_not_mem_of_pos {O : Set Pt} {s t : Pt} {k : ℕ}
    (h : LinkPath O s t k) (hk : 1 ≤ k) : t ∉ O :=
  start_not_mem_of_pos (path_symm h) hk

/-- Subdividing a clear segment at an intermediate point on it
keeps both pieces clear. -/
theorem clear_of_mem_segment {O : Set Pt} {s x t : Pt}
    (h : Clear O s t) (hx : x ∈ segment ℝ s t) :
    Clear O s x ∧ Clear O x t := by
  constructor
  · exact h.mono_left ((convex_segment (𝕜 := ℝ) s t).segment_subset (left_mem_segment ℝ s t) hx)
  · exact h.mono_left ((convex_segment (𝕜 := ℝ) s t).segment_subset hx (right_mem_segment ℝ s t))

/-- The visibility pairs among `n` vertices number at most
`n ^ 2`: the quadratic scale a subquadratic algorithm must beat. -/
theorem card_pairs_le (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)).card ≤ n ^ 2 := by
  simp [sq]

/-- Scale arithmetic: `n * log₂ n ≤ n ^ 2`, and the
`n ^ (3/2)` scale squared is `n ^ 3 < n ^ 4 = (n ^ 2) ^ 2`
for `n ≥ 2`, so genuinely subquadratic scales exist. -/
theorem scale_window (n : ℕ) (hn : 2 ≤ n) :
    n * Nat.log2 n ≤ n ^ 2 ∧ n ^ 3 < (n ^ 2) ^ 2 := by
  constructor
  · calc n * Nat.log2 n ≤ n * n :=
          Nat.mul_le_mul_left n (Nat.log2_le_self n)
      _ = n ^ 2 := (sq n).symm
  · have h4 : (n ^ 2) ^ 2 = n ^ 4 := by ring
    rw [h4]
    calc n ^ 3 = n ^ 2 * n := by ring
      _ < n ^ 2 * n ^ 2 := by
          have hnn : n < n ^ 2 := by nlinarith
          exact Nat.mul_lt_mul_of_pos_left hnn (by positivity)
      _ = n ^ 4 := by ring

theorem main_subcase :
    (∀ s t : Pt, LinkPath (∅ : Set Pt) s t 1) ∧
    (∀ (O : Set Pt) (s t : Pt), s ≠ t → ¬ Clear O s t →
      ∀ k : ℕ, LinkPath O s t k → 2 ≤ k) ∧
    (∀ n : ℕ, 2 ≤ n → n ^ 3 < (n ^ 2) ^ 2) :=
  ⟨fun s t => path_one_empty s t,
   fun _ _ _ hst hblock _ h => two_le_of_blocked hst hblock h,
   fun n hn => (scale_window n hn).2⟩

end MinLinkSubcases

#print axioms MinLinkSubcases.clear_symm
#print axioms MinLinkSubcases.clear_self
#print axioms MinLinkSubcases.path_trans
#print axioms MinLinkSubcases.path_symm
#print axioms MinLinkSubcases.path_mono_obstacle
#print axioms MinLinkSubcases.path_two_of_clear
#print axioms MinLinkSubcases.two_le_of_blocked
#print axioms MinLinkSubcases.shortcut_le
#print axioms MinLinkSubcases.path_one_empty
#print axioms MinLinkSubcases.min_one_empty
#print axioms MinLinkSubcases.start_not_mem_of_pos
#print axioms MinLinkSubcases.end_not_mem_of_pos
#print axioms MinLinkSubcases.clear_of_mem_segment
#print axioms MinLinkSubcases.card_pairs_le
#print axioms MinLinkSubcases.scale_window
#print axioms MinLinkSubcases.main_subcase
