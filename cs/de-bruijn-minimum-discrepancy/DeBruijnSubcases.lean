import Mathlib.Tactic

/-!
# de-bruijn-minimum-discrepancy — subcases (explicitly non-progress)

Stated problem: the discrepancy of a string over an alphabet is the
maximum, over all substrings, of (count of the most frequent symbol
minus count of the least frequent symbol).  A de Bruijn sequence of
order `n` over `k` symbols is a cyclic string of length `k ^ n`
containing every length-`n` word exactly once.  Its discrepancy is
at least `n` (the run `a ^ n` occurs); discrepancy `n` is attainable
for `k = 2`, discrepancy `n + 1` for every `k`, and it is conjectured
that `n` is attainable except for `n = 2`, `k = 3, 4`.  This file
uses its own explicit definitions and is **not** claimed as a proof
of the posed target; the general conjecture is untouched.

Genuine attempt (double thinking time): exact enumeration of all
de Bruijn cycles for `(k, n) = (2, 4), (2, 5), (3, 2), (4, 2),
(3, 3)`, successor-swap annealing, and discrepancy-pruned
backtracking search, which found discrepancy-`n` examples for
`(5, 2), (6, 2), (4, 3), (3, 4)` where annealing had stalled at
`n + 1` or above (side probes, summarised in the evidence README).

Proved here, explicitly non-progress for the posed target:
monotonicity of the discrepancy bound, the trivial length bound,
the run lower bound (a length-`n` constant segment forces
discrepancy at least `n` when another symbol exists), and explicit
de Bruijn examples attaining discrepancy `3` for `(3, 2)` and
`(4, 2)` (the conjectured exceptions), `2` for `(5, 2)` and `3`
for `(3, 3)`.
-/

namespace DeBruijn

variable {k : ℕ}

/-- Cyclic substrings of `s` are segments of `s ++ s` of length at
most `s.length`.  `DiscLE s D` says every cyclic substring has
symbol counts differing by at most `D`. -/
def DiscLE (s : List (Fin k)) (D : ℕ) : Prop :=
  ∀ a b : Fin k, ∀ i j : Fin (2 * s.length + 1), i ≤ j →
    j.val - i.val ≤ s.length →
    (((s ++ s).drop i.val).take (j.val - i.val)).count a ≤
      (((s ++ s).drop i.val).take (j.val - i.val)).count b + D

/-- Cyclic length-`n` windows of `s`. -/
def windows (n : ℕ) (s : List (Fin k)) : List (List (Fin k)) :=
  (List.range s.length).map fun i => ((s.drop i) ++ s).take n

/-- `s` is a de Bruijn sequence of order `n`: length `k ^ n` and
all cyclic length-`n` windows distinct (hence all words occur). -/
def IsDB (n : ℕ) (s : List (Fin k)) : Prop :=
  s.length = k ^ n ∧ (windows n s).Nodup

instance (s : List (Fin k)) (D : ℕ) : Decidable (DiscLE s D) := by
  unfold DiscLE; infer_instance

instance (n : ℕ) (s : List (Fin k)) : Decidable (IsDB n s) := by
  unfold IsDB; infer_instance

theorem discLE_mono {s : List (Fin k)} {D E : ℕ} (h : DiscLE s D)
    (hDE : D ≤ E) : DiscLE s E := by
  intro a b i j hij hlen
  have := h a b i j hij hlen
  omega

theorem discLE_of_length_le {s : List (Fin k)} {D : ℕ}
    (h : s.length ≤ D) : DiscLE s D := by
  intro a b i j hij hlen
  have h1 : (((s ++ s).drop i.val).take (j.val - i.val)).count a ≤
      (((s ++ s).drop i.val).take (j.val - i.val)).length :=
    List.count_le_length
  have h2 : (((s ++ s).drop i.val).take (j.val - i.val)).length ≤
      j.val - i.val := List.length_take_le _ _
  omega

/-- The run lower bound: a constant segment of length `n`, with a
second symbol available, forces discrepancy at least `n`. -/
theorem le_of_constant_segment {s : List (Fin k)} {D n i : ℕ}
    {a b : Fin k} (hab : a ≠ b) (hD : DiscLE s D)
    (hi : i + n ≤ 2 * s.length) (hn : n ≤ s.length)
    (hseg : ((s ++ s).drop i).take n = List.replicate n a) :
    n ≤ D := by
  have h := hD a b ⟨i, by omega⟩ ⟨i + n, by omega⟩
    (by simp) (by simp; omega)
  simp only [] at h
  rw [show i + n - i = n from by omega, hseg] at h
  simp [List.count_replicate, hab] at h
  exact h

theorem discLE_nil (D : ℕ) : DiscLE ([] : List (Fin k)) D :=
  discLE_of_length_le (by simp)

theorem discLE_singleton (a : Fin k) : DiscLE [a] 1 :=
  discLE_of_length_le (by simp)

/-- Explicit example: `(k, n) = (3, 2)`, discrepancy `3 = n + 1`
(the conjectured exception). -/
theorem example_3_2 :
    IsDB 2 ([0, 1, 0, 2, 1, 1, 2, 2, 0] : List (Fin 3)) ∧
      DiscLE ([0, 1, 0, 2, 1, 1, 2, 2, 0] : List (Fin 3)) 3 := by
  decide +kernel

/-- Explicit example: `(k, n) = (4, 2)`, discrepancy `3 = n + 1`
(the conjectured exception). -/
theorem example_4_2 :
    IsDB 2 ([0, 1, 0, 2, 1, 1, 3, 0, 3, 1, 2, 2, 3, 3, 2, 0] : List (Fin 4)) ∧
      DiscLE ([0, 1, 0, 2, 1, 1, 3, 0, 3, 1, 2, 2, 3, 3, 2, 0] : List (Fin 4)) 3 := by
  decide +kernel

/-- Explicit example: `(k, n) = (5, 2)`, discrepancy `2 = n`. -/
theorem example_5_2 :
    IsDB 2 ([0, 4, 1, 3, 2, 2, 0, 1, 4, 4, 3, 3, 0, 2, 1, 1, 2, 4,
      0, 3, 4, 2, 3, 1, 0] : List (Fin 5)) ∧
      DiscLE ([0, 4, 1, 3, 2, 2, 0, 1, 4, 4, 3, 3, 0, 2, 1, 1, 2, 4,
        0, 3, 4, 2, 3, 1, 0] : List (Fin 5)) 2 := by
  decide +kernel

/-- Explicit example: `(k, n) = (3, 3)`, discrepancy `3 = n`. -/
theorem example_3_3 :
    IsDB 3 ([0, 1, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 0,
      1, 0, 1, 2, 2, 2, 1, 0, 0] : List (Fin 3)) ∧
      DiscLE ([0, 1, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 0,
        1, 0, 1, 2, 2, 2, 1, 0, 0] : List (Fin 3)) 3 := by
  decide +kernel

theorem main_subcase :
    (∀ {s : List (Fin k)} {D E : ℕ}, DiscLE s D → D ≤ E →
      DiscLE s E) ∧
    (∀ {s : List (Fin k)} {D : ℕ}, s.length ≤ D → DiscLE s D) ∧
    IsDB 2 ([0, 1, 0, 2, 1, 1, 2, 2, 0] : List (Fin 3)) ∧
    DiscLE ([0, 1, 0, 2, 1, 1, 2, 2, 0] : List (Fin 3)) 3 ∧
    IsDB 3 ([0, 1, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 0,
      1, 0, 1, 2, 2, 2, 1, 0, 0] : List (Fin 3)) ∧
    DiscLE ([0, 1, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 0,
      1, 0, 1, 2, 2, 2, 1, 0, 0] : List (Fin 3)) 3 :=
  ⟨fun h hDE => discLE_mono h hDE,
    fun h => discLE_of_length_le h,
    example_3_2.1, example_3_2.2, example_3_3.1, example_3_3.2⟩

end DeBruijn

#print axioms DeBruijn.discLE_mono
#print axioms DeBruijn.discLE_of_length_le
#print axioms DeBruijn.le_of_constant_segment
#print axioms DeBruijn.example_3_2
#print axioms DeBruijn.example_4_2
#print axioms DeBruijn.example_5_2
#print axioms DeBruijn.example_3_3
#print axioms DeBruijn.main_subcase
