import Mathlib.Tactic

/-!
# shuffle-square-two-cuts — subcases (explicitly non-progress)

Stated problem: a shuffle square is a word whose letters can be
split into two equal subsequences, for example `010212`
(`012` and `012`).  Take a word on two letters in which each
letter occurs an even number of times.  Can it always be cut
into three pieces (some may be empty) that can be put together
again, in some order, to a shuffle square?

The upstream definitions were not in the extracted statement, so
this file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The general conjecture
itself is untouched.

Genuine attempt: exhaustive search over all even-count binary
words (shuffle-square test by diff-queue breadth-first search;
zero, one and two cuts) found that one cut already suffices up
to length `22`, and random even-count words of lengths `24`,
`36` and `40` also needed at most one cut (see the evidence
README).  That computation is a side probe, not formalised.

Proved subcases, explicitly non-progress:
* shuffle squares are closed under append, and `u ++ u` is a
  shuffle square;
* a shuffle square has even length and every letter occurs an
  even number of times in it;
* every word with at most four runs (in decomposed form
  `a^i b^j a^k b^l` with `i + k` and `j + l` even) needs at
  most two cuts;
* every word in which one letter occurs exactly twice and the
  other an even number of times (in decomposed form) needs at
  most two cuts.
-/

namespace ShuffleSquareCS

variable {α : Type*}

/-- Interleaving (shuffle) of two words: `Merge x y z` means `z`
is formed by merging the subsequences `x` and `y`, preserving
the internal order of each. -/
inductive Merge : List α → List α → List α → Prop
  | nil : Merge [] [] []
  | left {a : α} {x y z : List α} : Merge x y z → Merge (a :: x) y (a :: z)
  | right {a : α} {x y z : List α} : Merge x y z → Merge x (a :: y) (a :: z)

/-- A shuffle square: a merge of a word with itself. -/
def ShuffleSquare (w : List α) : Prop := ∃ u, Merge u u w

/-- `w` can be cut into three pieces which can be reassembled,
in some order, to a shuffle square. -/
def TwoCuts (w : List α) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧
    (ShuffleSquare (a ++ b ++ c) ∨ ShuffleSquare (a ++ c ++ b) ∨
     ShuffleSquare (b ++ a ++ c) ∨ ShuffleSquare (b ++ c ++ a) ∨
     ShuffleSquare (c ++ a ++ b) ∨ ShuffleSquare (c ++ b ++ a))

theorem merge_nil_left (y : List α) : Merge [] y y := by
  induction y with
  | nil => exact Merge.nil
  | cons a y ih => exact Merge.right ih

theorem merge_nil_right (x : List α) : Merge x [] x := by
  induction x with
  | nil => exact Merge.nil
  | cons a x ih => exact Merge.left ih

theorem merge_append {x₁ y₁ z₁ x₂ y₂ z₂ : List α}
    (h₁ : Merge x₁ y₁ z₁) (h₂ : Merge x₂ y₂ z₂) :
    Merge (x₁ ++ x₂) (y₁ ++ y₂) (z₁ ++ z₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left _ ih => exact Merge.left ih
  | right _ ih => exact Merge.right ih

theorem merge_length {x y z : List α} (h : Merge x y z) :
    z.length = x.length + y.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp [ih, Nat.add_right_comm]
  | right _ ih => simp [ih, Nat.add_assoc]

theorem merge_countP {p : α → Bool} {x y z : List α} (h : Merge x y z) :
    z.countP p = x.countP p + y.countP p := by
  induction h with
  | nil => rfl
  | left _ ih => simp [List.countP_cons, ih, Nat.add_right_comm]
  | right _ ih => simp [List.countP_cons, ih, Nat.add_assoc]

/-- A shuffle square has even length. -/
theorem shuffleSquare_length_even {w : List α} (h : ShuffleSquare w) :
    Even w.length := by
  obtain ⟨u, hu⟩ := h
  rw [merge_length hu]
  exact ⟨u.length, by omega⟩

/-- Every letter occurs an even number of times in a shuffle
square (for any decidable letter predicate). -/
theorem shuffleSquare_countP_even {p : α → Bool} {w : List α}
    (h : ShuffleSquare w) : Even (w.countP p) := by
  obtain ⟨u, hu⟩ := h
  rw [merge_countP hu]
  exact ⟨u.countP p, by omega⟩

/-- Shuffle squares are closed under append. -/
theorem shuffleSquare_append {x y : List α}
    (hx : ShuffleSquare x) (hy : ShuffleSquare y) :
    ShuffleSquare (x ++ y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨u ++ v, merge_append hu hv⟩

/-- Two copies of any word form a shuffle square. -/
theorem shuffleSquare_self_append (u : List α) : ShuffleSquare (u ++ u) :=
  ⟨u, by simpa using merge_append (merge_nil_right u) (merge_nil_left u)⟩

theorem merge_replicate (m n : ℕ) (a : α) :
    Merge (List.replicate m a) (List.replicate n a)
      (List.replicate (m + n) a) := by
  induction m with
  | zero => simpa using merge_nil_left (List.replicate n a)
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h, List.replicate_succ, List.replicate_succ]
      exact Merge.left ih

theorem shuffleSquare_replicate_even (a : α) (p : ℕ) :
    ShuffleSquare (List.replicate (2 * p) a) :=
  ⟨List.replicate p a, by
    rw [two_mul]
    exact merge_replicate p p a⟩

/-- Two even blocks form a shuffle square. -/
theorem shuffleSquare_two_blocks (a b : α) (p q : ℕ) :
    ShuffleSquare (List.replicate (2 * p) a ++ List.replicate (2 * q) b) :=
  shuffleSquare_append (shuffleSquare_replicate_even a p)
    (shuffleSquare_replicate_even b q)

theorem twoCuts_of_shuffleSquare {w : List α} (h : ShuffleSquare w) :
    TwoCuts w :=
  ⟨w, [], [], by simp, Or.inl (by simpa using h)⟩

/-- At most four runs: `a^i b^j a^k b^l` with `i + k` and
`j + l` even needs at most two cuts.  Cut after the second and
third runs and move the third run to the front, giving two even
blocks. -/
theorem twoCuts_four_runs {a b : α} {i j k l : ℕ}
    (hik : Even (i + k)) (hjl : Even (j + l)) :
    TwoCuts (List.replicate i a ++ List.replicate j b ++
      List.replicate k a ++ List.replicate l b) := by
  obtain ⟨p, hp⟩ := hik
  obtain ⟨q, hq⟩ := hjl
  refine ⟨List.replicate i a ++ List.replicate j b,
    List.replicate k a, List.replicate l b, by simp [List.append_assoc], ?_⟩
  refine Or.inr (Or.inr (Or.inl ?_))
  have e1 : List.replicate k a ++ List.replicate i a
      = List.replicate (2 * p) a := by
    rw [← List.replicate_add]
    congr 1
    omega
  have e2 : List.replicate j b ++ List.replicate l b
      = List.replicate (2 * q) b := by
    rw [← List.replicate_add]
    congr 1
    omega
  have e : List.replicate k a ++
        (List.replicate i a ++ List.replicate j b) ++ List.replicate l b
      = List.replicate (2 * p) a ++ List.replicate (2 * q) b := by
    calc List.replicate k a ++
          (List.replicate i a ++ List.replicate j b) ++ List.replicate l b
        = (List.replicate k a ++ List.replicate i a) ++
            (List.replicate j b ++ List.replicate l b) := by
          simp only [← List.append_assoc]
      _ = List.replicate (2 * p) a ++ List.replicate (2 * q) b := by
          rw [e1, e2]
  rw [e]
  exact shuffleSquare_two_blocks a b p q

/-- At most three runs, as a special case. -/
theorem twoCuts_three_runs {a b : α} {i j k : ℕ}
    (hik : Even (i + k)) (hj : Even j) :
    TwoCuts (List.replicate i a ++ List.replicate j b ++
      List.replicate k a) := by
  have h := twoCuts_four_runs (a := a) (b := b) (i := i) (j := j)
    (k := k) (l := 0) hik (by simpa using hj)
  simpa using h

/-- The pattern `a^X b a^Y b` with `X + Y = 2p` and `Y ≤ p` is
already a shuffle square, with `u = a^p b`. -/
theorem shuffleSquare_pattern {a b : α} {X Y p : ℕ}
    (hXY : X + Y = p + p) (hY : Y ≤ p) :
    ShuffleSquare (List.replicate X a ++ [b] ++
      List.replicate Y a ++ [b]) := by
  refine ⟨List.replicate p a ++ [b], ?_⟩
  have h1 : Merge (List.replicate p a) (List.replicate (X - p) a)
      (List.replicate X a) := by
    have h := merge_replicate p (X - p) a
    rwa [show p + (X - p) = X by omega] at h
  have h2 : Merge [b] [] [b] := Merge.left Merge.nil
  have h := merge_append
    (merge_append
      (merge_append h1 h2)
      (merge_nil_left (List.replicate Y a)))
    (merge_nil_left [b])
  simpa [List.append_assoc, ← List.replicate_add,
    show X - p + Y = p by omega] using h

/-- One letter occurring exactly twice: `a^x b a^y b a^z` with
`x + y + z` even needs at most two cuts.  Move the last block
to the front and order the two `b`-blocks so that the middle
`a`-block has length at most half the total. -/
theorem twoCuts_two_bs {a b : α} {x y z : ℕ}
    (h : Even (x + y + z)) :
    TwoCuts (List.replicate x a ++ [b] ++ List.replicate y a ++
      [b] ++ List.replicate z a) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨List.replicate x a ++ [b], List.replicate y a ++ [b],
    List.replicate z a, by simp [List.append_assoc], ?_⟩
  by_cases hy : y ≤ p
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    have e : List.replicate z a ++ (List.replicate x a ++ [b]) ++
          (List.replicate y a ++ [b])
        = List.replicate (z + x) a ++ [b] ++
          List.replicate y a ++ [b] := by
      simp only [← List.append_assoc, ← List.replicate_add]
    rw [e]
    exact shuffleSquare_pattern (p := p) (by omega) hy
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    have e : List.replicate z a ++ (List.replicate y a ++ [b]) ++
          (List.replicate x a ++ [b])
        = List.replicate (z + y) a ++ [b] ++
          List.replicate x a ++ [b] := by
      simp only [← List.append_assoc, ← List.replicate_add]
    rw [e]
    exact shuffleSquare_pattern (p := p) (by omega) (by omega)

/-- Combined subcase statement. -/
theorem main_subcase {a b : α} {i j k l x y z : ℕ}
    (hik : Even (i + k)) (hjl : Even (j + l))
    (hxyz : Even (x + y + z)) :
    TwoCuts (List.replicate i a ++ List.replicate j b ++
        List.replicate k a ++ List.replicate l b) ∧
      TwoCuts (List.replicate x a ++ [b] ++ List.replicate y a ++
        [b] ++ List.replicate z a) :=
  ⟨twoCuts_four_runs hik hjl, twoCuts_two_bs hxyz⟩

#print axioms shuffleSquare_append
#print axioms shuffleSquare_self_append
#print axioms shuffleSquare_length_even
#print axioms shuffleSquare_countP_even
#print axioms twoCuts_four_runs
#print axioms twoCuts_three_runs
#print axioms shuffleSquare_pattern
#print axioms twoCuts_two_bs
#print axioms main_subcase

end ShuffleSquareCS
