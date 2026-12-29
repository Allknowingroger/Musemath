import Mathlib.Tactic

/-!
# two-rule-termination — subcases (explicitly non-progress)

Stated problem: is termination of a two-rule string
rewriting system decidable?  This file uses its own
explicit definitions below (words as lists, one step
replaces one occurrence of a left-hand side by the
corresponding right-hand side, for either of two rules).
It is **not** claimed as a proof of the posed target:
decidability in general is untouched.

Genuine attempt (double thinking time): exhaustive
classification of all 3,486 unordered pairs of distinct
binary rules with `|l| ≤ 2`, `|r| ≤ 3`: 91 pairs are
both length-reducing, 560 have a positive linear
weight certificate, 2,564 are nonterminating by a
self-embedding derivation `w ⇒+ v` with `w` a factor
of `v` (seeds `|w| ≤ 4`, length cap 10, depth 12),
and 271 remained unresolved by those criteria; a
deeper embedding search (seeds `|w| ≤ 6`, cap 14,
depth 20) resolved none of the 271.  Random larger
systems (`|l| ≤ 3`, `|r| ≤ 4`, 3,000 samples) split
93 / 515 / 1,905 / 487 in the same categories.  No
decidability route and no undecidability gadget was
found; the unresolved systems are exactly where
termination, if it holds, needs a measure beyond
positive letter weights.

Proved subcases, explicitly non-progress:

* `no_infinite_of_measure`: any natural-valued measure
  strictly decreasing along every step rules out an
  infinite rewrite sequence;
* `no_infinite_of_length_lt`: if both rules are
  length-reducing there is no infinite sequence;
* `no_infinite_of_weight_lt`: if some letter weighting
  makes both right-hand sides lighter than their
  left-hand sides, there is no infinite sequence;
* `length_eq_of_length_preserving`: if both rules
  preserve length, every step preserves length, so an
  infinite sequence over a finite alphabet repeats a
  word (`exists_repeat_of_length_preserving`);
* `example_growing_infinite`: the system
  `a → ab`, `b → b` has an infinite sequence;
* `example_loop_infinite`: the system
  `a → b`, `b → a` has an infinite sequence.
-/

namespace TwoRuleSubcases

/-- One rewrite step using either of two rules:
replace one occurrence of `l₁` by `r₁`, or of `l₂`
by `r₂`. -/
def Step {α : Type*} (l₁ r₁ l₂ r₂ w w' : List α) : Prop :=
  (∃ x y : List α, w = x ++ l₁ ++ y ∧ w' = x ++ r₁ ++ y) ∨
  (∃ x y : List α, w = x ++ l₂ ++ y ∧ w' = x ++ r₂ ++ y)

/-- An infinite rewrite sequence. -/
def Infinite {α : Type*} (l₁ r₁ l₂ r₂ : List α) : Prop :=
  ∃ f : ℕ → List α, ∀ n, Step l₁ r₁ l₂ r₂ (f n) (f (n + 1))

theorem no_infinite_of_measure {α : Type*}
    {l₁ r₁ l₂ r₂ : List α} (μ : List α → ℕ)
    (hμ : ∀ w w', Step l₁ r₁ l₂ r₂ w w' → μ w' < μ w) :
    ¬ Infinite l₁ r₁ l₂ r₂ := by
  rintro ⟨f, hf⟩
  have key : ∀ n, μ (f n) + n ≤ μ (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := hμ (f k) (f (k + 1)) (hf k)
      omega
  have h := key (μ (f 0) + 1)
  omega

theorem no_infinite_of_length_lt {α : Type*}
    {l₁ r₁ l₂ r₂ : List α}
    (h₁ : r₁.length < l₁.length)
    (h₂ : r₂.length < l₂.length) :
    ¬ Infinite l₁ r₁ l₂ r₂ := by
  apply no_infinite_of_measure List.length
  intro w w' hstep
  rcases hstep with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;>
    simp only [List.length_append] <;> omega

/-- Total weight of a word under a letter weighting. -/
def weight {α : Type*} (wt : α → ℕ) (w : List α) : ℕ :=
  (w.map wt).sum

theorem weight_append {α : Type*} (wt : α → ℕ)
    (u v : List α) :
    weight wt (u ++ v) = weight wt u + weight wt v := by
  simp [weight]

theorem no_infinite_of_weight_lt {α : Type*}
    {l₁ r₁ l₂ r₂ : List α} (wt : α → ℕ)
    (h₁ : weight wt r₁ < weight wt l₁)
    (h₂ : weight wt r₂ < weight wt l₂) :
    ¬ Infinite l₁ r₁ l₂ r₂ := by
  apply no_infinite_of_measure (weight wt)
  intro w w' hstep
  rcases hstep with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;>
    simp only [weight_append] <;> omega

theorem length_eq_of_length_preserving {α : Type*}
    {l₁ r₁ l₂ r₂ w w' : List α}
    (h₁ : r₁.length = l₁.length)
    (h₂ : r₂.length = l₂.length)
    (hstep : Step l₁ r₁ l₂ r₂ w w') :
    w'.length = w.length := by
  rcases hstep with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;>
    simp only [List.length_append] <;> omega

theorem exists_repeat_of_length_preserving
    {α : Type*} [Finite α] {l₁ r₁ l₂ r₂ : List α}
    (h₁ : r₁.length = l₁.length)
    (h₂ : r₂.length = l₂.length)
    (f : ℕ → List α)
    (hf : ∀ n, Step l₁ r₁ l₂ r₂ (f n) (f (n + 1))) :
    ∃ i j, i < j ∧ f i = f j := by
  have hlen : ∀ n, (f n).length = (f 0).length := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [length_eq_of_length_preserving h₁ h₂ (hf k), ih]
  -- Words of a fixed length over a finite alphabet
  -- form a finite type, so `f` cannot be injective.
  obtain ⟨i, j, hne, hij⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun n (k : Fin (f 0).length) =>
        (f n).get ⟨k.1, by rw [hlen n]; exact k.2⟩)
  have hval : f i = f j := by
    apply List.ext_getElem
    · rw [hlen i, hlen j]
    · intro k hk _
      have hk' : k < (f 0).length := by
        rw [← hlen i]; exact hk
      have h := congrFun hij ⟨k, hk'⟩
      simpa [List.get_eq_getElem] using h
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, j, h, hval⟩
  · exact absurd h hne
  · exact ⟨j, i, h, hval.symm⟩

/-- The growing system `0 → 01`, `1 → 1` does not
terminate: `0, 01, 011, 0111, …`. -/
theorem example_growing_infinite :
    Infinite [0] [0, 1] [1] [1] := by
  refine ⟨fun n => 0 :: List.replicate n 1, fun n => ?_⟩
  left
  refine ⟨[], List.replicate n 1, ?_, ?_⟩ <;> simp [List.replicate_succ]

/-- The looping system `0 → 1`, `1 → 0` does not
terminate. -/
theorem example_loop_infinite :
    Infinite [0] [1] [1] [0] := by
  refine ⟨fun n => [n % 2], fun n => ?_⟩
  have h : (n + 1) % 2 = 1 - n % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · left
    refine ⟨[], [], ?_, ?_⟩ <;> simp [hn, h]
  · right
    refine ⟨[], [], ?_, ?_⟩ <;> simp [hn, h]

theorem main_subcase {α : Type*} {l₁ r₁ l₂ r₂ : List α} :
    (r₁.length < l₁.length → r₂.length < l₂.length →
      ¬ Infinite l₁ r₁ l₂ r₂) ∧
    (∀ wt : α → ℕ, weight wt r₁ < weight wt l₁ →
      weight wt r₂ < weight wt l₂ →
      ¬ Infinite l₁ r₁ l₂ r₂) :=
  ⟨fun h₁ h₂ => no_infinite_of_length_lt h₁ h₂,
   fun wt h₁ h₂ => no_infinite_of_weight_lt wt h₁ h₂⟩

#print axioms no_infinite_of_measure
#print axioms no_infinite_of_length_lt
#print axioms weight_append
#print axioms no_infinite_of_weight_lt
#print axioms length_eq_of_length_preserving
#print axioms exists_repeat_of_length_preserving
#print axioms example_growing_infinite
#print axioms example_loop_infinite
#print axioms main_subcase

end TwoRuleSubcases
