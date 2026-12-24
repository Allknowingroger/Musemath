import Mathlib.Tactic

/-!
# srs-aaa-babb — subcases (explicitly non-progress)

Words over `{a, b}` rewrite by `aaa → ε` and `babb → abbba`.
Whether every rewrite sequence is finite is the posed target
(unknown; automatic termination methods fail on it).

This file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The general termination
question is untouched.

Genuine attempt (side probe, not formalised; see the evidence
README): in gap coordinates (a-counts between successive `b`s)
the second rule is `(u,1,0,v) → (u+1,0,0,v+1)` and the first
subtracts 3 from a gap; exhaustive cycle search to depth 30
(gaps capped at 12) from all gap vectors with entries `< 4` for
at most 6 `b`s, and 3000 sampled starts for 7 and 8 `b`s, found
no loop, and no weighted-gap potential can work (it would need
`wᵢ > wᵢ₋₁ + wᵢ₊₂` at every position).

Proved here, explicitly non-progress:
* the number of `b`s is invariant under both rules
  (`countB_step`);
* the `aaa` rule shortens the word by exactly 3 and the `babb`
  rule lengthens it by exactly 1 (`length_step_aaa`,
  `length_step_babb`);
* a word with at most two `b`s admits no infinite rewrite
  sequence, since the second rule needs three `b`s and the
  first strictly shortens (`no_infinite_of_countB_le_two`);
* in particular a word with no `b` admits no infinite rewrite
  sequence (`no_infinite_of_countB_eq_zero`).
-/

namespace SrsCS

/-- The two letters. -/
inductive Letter
  | a
  | b
deriving DecidableEq

open Letter

/-- One rewrite step: replace a factor `aaa` by the empty word,
or a factor `babb` by `abbba`. -/
def Step (w v : List Letter) : Prop :=
  (∃ x y : List Letter, w = x ++ [a, a, a] ++ y ∧ v = x ++ y) ∨
  (∃ x y : List Letter, w = x ++ [b, a, b, b] ++ y ∧
    v = x ++ [a, b, b, b, a] ++ y)

/-- The number of `b`s in a word. -/
def countB (w : List Letter) : ℕ := w.countP (· = b)

theorem countB_append (x y : List Letter) :
    countB (x ++ y) = countB x + countB y := by
  simp [countB, List.countP_append]

/-- The number of `b`s is invariant under both rules. -/
theorem countB_step {w v : List Letter} (h : Step w v) :
    countB v = countB w := by
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ <;>
    simp [countB]

/-- The `aaa` rule shortens the word by exactly 3. -/
theorem length_step_aaa {x y : List Letter} :
    (x ++ y).length + 3 = (x ++ [a, a, a] ++ y).length := by
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- The `babb` rule lengthens the word by exactly 1. -/
theorem length_step_babb {x y : List Letter} :
    (x ++ [a, b, b, b, a] ++ y).length =
      (x ++ [b, a, b, b] ++ y).length + 1 := by
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- A word containing the factor `babb` has at least three `b`s. -/
theorem three_le_countB_of_babb {x y : List Letter} :
    3 ≤ countB (x ++ [b, a, b, b] ++ y) := by
  have h : countB [b, a, b, b] = 3 := rfl
  simp only [countB_append, h]
  omega

/-- From a word with at most two `b`s, every step strictly
shortens the word: the second rule needs three `b`s, and the
`b`-count is invariant, so only the first rule can fire. -/
theorem length_lt_of_step_of_countB_le_two {w v : List Letter}
    (hw : countB w ≤ 2) (h : Step w v) : v.length < w.length := by
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
  · have := length_step_aaa (x := x) (y := y)
    omega
  · have h3 := three_le_countB_of_babb (x := x) (y := y)
    omega

/-- A word with at most two `b`s admits no infinite rewrite
sequence. -/
theorem no_infinite_of_countB_le_two (f : ℕ → List Letter)
    (hstep : ∀ n, Step (f n) (f (n + 1)))
    (h0 : countB (f 0) ≤ 2) : False := by
  have hcount : ∀ n, countB (f n) ≤ 2 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := countB_step (hstep n)
      omega
  have hlen : ∀ n, (f n).length + n ≤ (f 0).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt := length_lt_of_step_of_countB_le_two
        (hcount n) (hstep n)
      omega
  have := hlen ((f 0).length + 1)
  omega

/-- In particular, a word with no `b` admits no infinite
rewrite sequence. -/
theorem no_infinite_of_countB_eq_zero (f : ℕ → List Letter)
    (hstep : ∀ n, Step (f n) (f (n + 1)))
    (h0 : countB (f 0) = 0) : False :=
  no_infinite_of_countB_le_two f hstep (by omega)

#print axioms countB_step
#print axioms length_step_aaa
#print axioms length_step_babb
#print axioms length_lt_of_step_of_countB_le_two
#print axioms no_infinite_of_countB_le_two
#print axioms no_infinite_of_countB_eq_zero

end SrsCS
