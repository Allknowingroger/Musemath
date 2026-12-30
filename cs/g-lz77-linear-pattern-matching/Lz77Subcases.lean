import Mathlib.Tactic

/-!
# Linear-time LZ77 pattern matching — subcases (explicitly non-progress)

Stated problem: pattern matching in LZ77-compressed text in time
linear in the compressed size (and the pattern).  This file uses its
own explicit definitions and is **not** claimed as a proof of the
posed target: no algorithm, and no running-time bound, is given.

What is proved is the primary/secondary occurrence landscape behind
compressed pattern matching.  An occurrence is a position whose
length-`m` window equals the pattern.  Copy transfer: if the window
at a source position equals the window at an occurrence position,
the source is also an occurrence — secondary occurrences inside a
copied LZ77 phrase come from earlier source occurrences, and
iterating the transfer strictly decreases the position, so chains
terminate.  Primary occurrences cross a phrase boundary; for a fixed
boundary `b` and pattern length `m`, every crossing start lies in
the interval `[b + 1 - m, b)`, which has at most `m - 1` elements.
A factorisation into nonempty phrases has at most as many phrases
as the text length.  Occurrences persist under appending text and
shift under prepending text; a constant pattern occurs at every
legal position of a constant text.

Genuine attempt (side probes, not formalised, lz95_search.py):
greedy LZ77 parsing and occurrence classification on random,
Fibonacci, Thue–Morse, periodic, Markov and block texts.  At
`n = 2000` the phrase count `z` ranged from `2` (`a^n`) and `5`
(periodic) through `16` (Fibonacci) and `21` (Thue–Morse) to `195`
(random binary) and `745` (random 26-letter).  For patterns sampled
as substrings, primary (boundary-crossing) occurrences stayed
`O(z)` with mean at most about `0.8 z` in the tested cases, while
secondary occurrences dominated on structured texts (e.g.
Fibonacci, `m = 10`: mean `147.4` occurrences, `8.7` primary,
`138.7` secondary, `z = 15`; periodic: about `298` occurrences,
about `1.3` primary).  Boundary near-candidate alignments
(longest common prefix at least `m / 2`) averaged at most about
`1.6` per boundary in the tested cases.  Secondary source chains
averaged `3.2` steps on Fibonacci text (max `7`) but were long on
periodic text, where each transfer decreases the position by only
the period.  No linear-time algorithm and no lower bound were found.
-/

namespace Lz77Subcases

variable {α : Type*}

/-- The pattern `p` occurs in the text `t` at position `i`. -/
def OccursAt (p t : List α) (i : ℕ) : Prop :=
  i + p.length ≤ t.length ∧ (t.drop i).take p.length = p

theorem occursAt_self (p : List α) : OccursAt p p 0 := by
  refine ⟨by simp, ?_⟩
  simp

theorem occursAt_nil (t : List α) (i : ℕ) (hi : i ≤ t.length) :
    OccursAt ([] : List α) t i := by
  exact ⟨by simpa using hi, by simp⟩

theorem length_le_of_occursAt {p t : List α} {i : ℕ}
    (h : OccursAt p t i) : p.length ≤ t.length :=
  le_trans (Nat.le_add_left _ _) h.1

theorem occursAt_append {p t u : List α} {i : ℕ}
    (h : OccursAt p t i) : OccursAt p (t ++ u) i := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega : i ≤ t.length)]
  rw [List.take_append_of_le_length]
  · exact h.2
  · rw [List.length_drop]
    omega

theorem occursAt_prepend {p t u : List α} {i : ℕ}
    (h : OccursAt p t i) : OccursAt p (u ++ t) (u.length + i) := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [List.drop_append]
  have hdrop : (u.drop (u.length + i)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp
  rw [hdrop]
  simp [h.2]

/-- Copy transfer: an occurrence inside a copied block comes from
the corresponding source position, provided the source window is
the same.  This is the secondary-occurrence mechanism. -/
theorem occursAt_of_window_eq {p t : List α} {i j : ℕ}
    (h : OccursAt p t i)
    (hwin : (t.drop j).take p.length = (t.drop i).take p.length)
    (hj : j + p.length ≤ t.length) : OccursAt p t j :=
  ⟨hj, by rw [hwin, h.2]⟩

/-- Iterating copy transfer to a strictly earlier source position
terminates: a chain of `k` transfers each decreasing the position
by at least one ends at a position at most `i - k`. -/
theorem chain_le {i k : ℕ} (f : ℕ → ℕ) (hf : ∀ n, f (n + 1) + 1 ≤ f n)
    (h0 : f 0 = i) : f k + k ≤ i := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      have := hf k
      omega

/-- A factorisation into nonempty phrases has at most as many
phrases as the text length: `z ≤ n`. -/
theorem card_le_length_concat {phrases : List (List α)}
    (hne : ∀ q ∈ phrases, q ≠ []) :
    phrases.length ≤ phrases.flatten.length := by
  induction phrases with
  | nil => simp
  | cons q rest ih =>
      have hq : q ≠ [] := hne q (by simp)
      have hrest : ∀ r ∈ rest, r ≠ [] :=
        fun r hr => hne r (List.mem_cons_of_mem q hr)
      have ih' := ih hrest
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have : 1 ≤ q.length := List.length_pos_of_ne_nil hq
      omega

/-- The starts of occurrences crossing a fixed boundary `b`
(pattern length `m`) lie in the interval `[b + 1 - m, b)`. -/
theorem crossing_mem_Ico {m b i : ℕ} (h1 : i < b) (h2 : b < i + m) :
    i ∈ Finset.Ico (b + 1 - m) b := by
  simp only [Finset.mem_Ico]
  omega

/-- Hence at most `m - 1` starts cross any fixed boundary. -/
theorem card_crossing_le (m b : ℕ) :
    (Finset.Ico (b + 1 - m) b).card ≤ m - 1 := by
  rw [Nat.card_Ico]
  omega

/-- A constant pattern occurs at every legal position of a
constant text: secondary occurrences can be as many as `n`. -/
theorem occursAt_replicate {a : α} {m n i : ℕ}
    (hi : i + m ≤ n) :
    OccursAt (List.replicate m a) (List.replicate n a) i := by
  refine ⟨by simp [hi], ?_⟩
  rw [List.drop_replicate, List.take_replicate]
  simp [Nat.min_eq_left (by omega : m ≤ n - i)]

theorem main_subcase {p t : List α} {i j : ℕ}
    (h : OccursAt p t i)
    (hwin : (t.drop j).take p.length = (t.drop i).take p.length)
    (hj : j + p.length ≤ t.length) (hji : j < i) :
    OccursAt p t j ∧ p.length ≤ t.length ∧ j + 1 ≤ i :=
  ⟨occursAt_of_window_eq h hwin hj, length_le_of_occursAt h, hji⟩

#print axioms occursAt_self
#print axioms occursAt_nil
#print axioms length_le_of_occursAt
#print axioms occursAt_append
#print axioms occursAt_prepend
#print axioms occursAt_of_window_eq
#print axioms chain_le
#print axioms card_le_length_concat
#print axioms crossing_mem_Ico
#print axioms card_crossing_le
#print axioms occursAt_replicate
#print axioms main_subcase

end Lz77Subcases
