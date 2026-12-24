import Mathlib.Tactic

/-!
# shear-relation-all-rationals — subcases (explicitly non-progress)

Stated problem: let `A = (1 l; 0 1)` and `B = (1 0; l 1)`.
Is it true that for every rational `l` with `0 < l < 1` two
different words in `A` and `B` (positive powers only) give
the same matrix?  Known: true if the numerator is at most
8, and for almost all denominators (Brenner–Charnow;
Jandhyala 2026, as stated in the brief).  The extracted
statement carried no usable Lean draft (it ended at the
draft marker), so this file uses its own explicit
definitions below: a word is a list of letters, evaluated
left to right as a product of the two shear matrices over
`ℚ`, represented as entry tuples.  It is **not** claimed
as a proof of the posed target.

Genuine attempt: bounded word search (entry-bounded BFS)
found coincidences for `l = 1/2, 1/3, 2/3, 1/4, 3/4`
(the first four are verified below), but none for
`l = 9/10` among the 726,290 distinct matrices with
entries at most 500 reached in that search, and no
symbolic identity for the family `l = 1/n` with block
exponents linear in `n` and at most four blocks.  The
general rational case, in particular numerator above 8,
resisted.

Proved subcases, explicitly non-progress:

* `eval_injective_of_ge_one`: for `1 ≤ l` distinct words
  give distinct matrices (the first letter is read off
  from comparing the `(1,1)` and `(2,1)` entries, then
  peel it off and induct); hence
* `coincidence_lt_one`: any coincidence of two different
  words forces `l < 1` — the threshold in the problem is
  sharp from above;
* explicit coincidences at `l = 1/2, 1/3, 2/3, 1/4`,
  each with two different nonempty words.
-/

namespace ShearSubcases

inductive Letter
  | A
  | B
  deriving DecidableEq

open Letter

/-- A `2 × 2` matrix over `ℚ` as `(a, b, c, d)` for
`[[a, b], [c, d]]`. -/
abbrev Mat := ℚ × ℚ × ℚ × ℚ

def mul (M N : Mat) : Mat :=
  (M.1 * N.1 + M.2.1 * N.2.2.1,
   M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
   M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

def letterMat (l : ℚ) : Letter → Mat
  | A => (1, l, 0, 1)
  | B => (1, 0, l, 1)

/-- Evaluate a word left to right. -/
def eval (l : ℚ) : List Letter → Mat
  | [] => (1, 0, 0, 1)
  | x :: xs => mul (letterMat l x) (eval l xs)

theorem eval_entries {l : ℚ} (hl : 0 ≤ l) (w : List Letter) :
    1 ≤ (eval l w).1 ∧ 1 ≤ (eval l w).2.2.2 ∧
    0 ≤ (eval l w).2.1 ∧ 0 ≤ (eval l w).2.2.1 := by
  induction w with
  | nil => exact ⟨le_refl 1, le_refl 1, le_refl 0, le_refl 0⟩
  | cons x xs ih =>
    obtain ⟨ha, hd, hb, hc⟩ := ih
    cases x <;> simp only [eval, mul, letterMat] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hl hc, mul_nonneg hl hb,
        mul_nonneg hl (le_trans zero_le_one hd),
        mul_nonneg hl (le_trans zero_le_one ha)]

theorem eval_cons_ne_id {l : ℚ} (hl : 0 < l) (x : Letter)
    (xs : List Letter) : eval l (x :: xs) ≠ (1, 0, 0, 1) := by
  obtain ⟨ha, hd, hb, hc⟩ := eval_entries hl.le xs
  cases x <;> simp only [eval, mul, letterMat] <;> intro h
  · have h2 := congrArg (fun M : Mat => M.2.1) h
    simp only at h2
    nlinarith [mul_pos hl (lt_of_lt_of_le zero_lt_one hd)]
  · have h3 := congrArg (fun M : Mat => M.2.2.1) h
    simp only at h3
    nlinarith [mul_pos hl (lt_of_lt_of_le zero_lt_one ha)]

/-- For `1 ≤ l`, an `A`-initial word has `(1,1)` entry
strictly above its `(2,1)` entry, while a `B`-initial
word has `(2,1)` entry at least its `(1,1)` entry. -/
theorem first_letter_read_off {l : ℚ} (hl : 1 ≤ l) :
    ∀ (x : Letter) (xs : List Letter),
      (x = A ∧ (eval l (x :: xs)).2.2.1 < (eval l (x :: xs)).1) ∨
      (x = B ∧ (eval l (x :: xs)).1 ≤ (eval l (x :: xs)).2.2.1) := by
  intro x xs
  obtain ⟨ha, hd, hb, hc⟩ := eval_entries (le_trans zero_le_one hl) xs
  have hlc : (eval l xs).2.2.1 ≤ l * (eval l xs).2.2.1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hc]
  have hla : (eval l xs).1 ≤ l * (eval l xs).1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (le_trans zero_le_one ha)]
  cases x
  · left
    refine ⟨rfl, ?_⟩
    simp only [eval, mul, letterMat]
    nlinarith
  · right
    refine ⟨rfl, ?_⟩
    simp only [eval, mul, letterMat]
    nlinarith

theorem eval_injective_of_ge_one {l : ℚ} (hl : 1 ≤ l) :
    Function.Injective (eval l) := by
  intro w
  induction w with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons y ys =>
      exact absurd h.symm
        (eval_cons_ne_id (lt_of_lt_of_le zero_lt_one hl) y ys)
  | cons x xs ih =>
    intro v h
    cases v with
    | nil =>
      exact absurd h
        (eval_cons_ne_id (lt_of_lt_of_le zero_lt_one hl) x xs)
    | cons y ys =>
      have hxy : x = y := by
        rcases first_letter_read_off hl x xs with ⟨hx, hlt⟩ | ⟨hx, hle⟩ <;>
          rcases first_letter_read_off hl y ys with ⟨hy, hlt'⟩ | ⟨hy, hle'⟩
        · rw [hx, hy]
        · rw [h] at hlt; exact absurd (lt_of_lt_of_le hlt hle') (lt_irrefl _)
        · rw [h] at hle; exact absurd (lt_of_le_of_lt hle hlt') (lt_irrefl _)
        · rw [hx, hy]
      subst hxy
      have htail : eval l xs = eval l ys := by
        have h1 := congrArg (fun M : Mat => M.1) h
        have h2 := congrArg (fun M : Mat => M.2.1) h
        have h3 := congrArg (fun M : Mat => M.2.2.1) h
        have h4 := congrArg (fun M : Mat => M.2.2.2) h
        cases x <;> simp only [eval, mul, letterMat] at h1 h2 h3 h4
        · -- A: c and d agree directly, then a and b
          have hc : (eval l xs).2.2.1 = (eval l ys).2.2.1 := by
            simpa using h3
          have hd : (eval l xs).2.2.2 = (eval l ys).2.2.2 := by
            simpa using h4
          have ha : (eval l xs).1 = (eval l ys).1 := by
            nlinarith [h1, hc]
          have hb : (eval l xs).2.1 = (eval l ys).2.1 := by
            nlinarith [h2, hd]
          exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
        · -- B: a and b agree directly, then c and d
          have ha : (eval l xs).1 = (eval l ys).1 := by
            simpa using h1
          have hb : (eval l xs).2.1 = (eval l ys).2.1 := by
            simpa using h2
          have hc : (eval l xs).2.2.1 = (eval l ys).2.2.1 := by
            nlinarith [h3, ha]
          have hd : (eval l xs).2.2.2 = (eval l ys).2.2.2 := by
            nlinarith [h4, hb]
          exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
      rw [ih htail]

/-- Any coincidence of two different words forces `l < 1`. -/
theorem coincidence_lt_one {l : ℚ} {w v : List Letter}
    (hne : w ≠ v) (h : eval l w = eval l v) : l < 1 := by
  by_contra hge
  exact hne (eval_injective_of_ge_one (le_of_not_gt hge) h)

theorem coincidence_half :
    eval (1 / 2) [A, B, B, B, B, A, B, B, B, B, A] =
      eval (1 / 2) [B, A, A, B, B, B, B, A, A, B] ∧
    [A, B, B, B, B, A, B, B, B, B, A] ≠
      [B, A, A, B, B, B, B, A, A, B] := by
  constructor
  · norm_num [eval, mul, letterMat]
  · decide

theorem coincidence_third :
    eval (1 / 3) [A, A, A, B, B, B, B, B, B, A] =
      eval (1 / 3) [B, A, A, A, A, A, A, B, B, B] ∧
    [A, A, A, B, B, B, B, B, B, A] ≠
      [B, A, A, A, A, A, A, B, B, B] := by
  constructor
  · norm_num [eval, mul, letterMat]
  · decide

theorem coincidence_two_thirds :
    eval (2 / 3) [A, B, B, B, A, A, A, A, A, A, B] =
      eval (2 / 3) [B, A, A, A, A, A, A, B, B, B, A] ∧
    [A, B, B, B, A, A, A, A, A, A, B] ≠
      [B, A, A, A, A, A, A, B, B, B, A] := by
  constructor
  · norm_num [eval, mul, letterMat]
  · decide

theorem coincidence_quarter :
    eval (1 / 4) [B, B, A, A, A, A, B, B, B, B] =
      eval (1 / 4) [A, A, B, B, B, B, B, B, B, B, A] ∧
    [B, B, A, A, A, A, B, B, B, B] ≠
      [A, A, B, B, B, B, B, B, B, B, A] := by
  constructor
  · norm_num [eval, mul, letterMat]
  · decide

/-- The posed existence statement, in these definitions,
for the four fractions above. -/
theorem exists_coincidence_examples :
    ∀ l : ℚ, l = 1 / 2 ∨ l = 1 / 3 ∨ l = 2 / 3 ∨ l = 1 / 4 →
      ∃ w v : List Letter, w ≠ v ∧ eval l w = eval l v := by
  intro l hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨_, _, coincidence_half.2, coincidence_half.1⟩
  · exact ⟨_, _, coincidence_third.2, coincidence_third.1⟩
  · exact ⟨_, _, coincidence_two_thirds.2, coincidence_two_thirds.1⟩
  · exact ⟨_, _, coincidence_quarter.2, coincidence_quarter.1⟩

#print axioms eval_injective_of_ge_one
#print axioms coincidence_lt_one
#print axioms exists_coincidence_examples

end ShearSubcases
