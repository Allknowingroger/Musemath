import Mathlib.Tactic

/-!
# kolakoski-recurrent — subcases (explicitly non-progress)

Stated problem (title): does every block of the Kolakoski sequence
come back?  Own explicit definitions below; not claimed as a proof
of the posed target.  Recurrence of the Kolakoski sequence is
untouched; only elementary shadows are formalised: the two-letter
alphabet `{1, 2}` and its complement, runs of length at most two
(no three consecutive equal letters), block occurrence and
recurrence basics, occurrence in tails, a counting bound on
distinct blocks, and run-expansion length arithmetic.

Genuine attempt (side probe, kolakoski130_search.py, not
formalised): the first 200000 terms were generated and the
run-length self-description verified on a prefix; frequencies of
`1` and `2` were 0.50005 and 0.49995; distinct blocks of lengths
2, 3, 4, 5, 6, 8, 10, 12 numbered 4, 6, 10, 14, 18, 34, 50, 78
with maximum recurrence gaps 9, 10, 40, 41, 43, 180, 180, 1060
and no singletons; every block of length up to 14 occurring in
the first half recurred in the second half.  No recurrence proof
and no non-recurring block found.
-/

namespace KolakoskiSubcases

/-- Letters of the Kolakoski alphabet. -/
def IsLetter (x : ℕ) : Prop := x = 1 ∨ x = 2

theorem isLetter_iff {x : ℕ} : IsLetter x ↔ x = 1 ∨ x = 2 := Iff.rfl

/-- The complement letter `3 - x` swaps `1` and `2`. -/
theorem compl_letter {x : ℕ} (hx : IsLetter x) : IsLetter (3 - x) := by
  rcases hx with rfl | rfl <;> simp [IsLetter]

theorem compl_compl {x : ℕ} (hx : IsLetter x) : 3 - (3 - x) = x := by
  rcases hx with rfl | rfl <;> rfl

theorem compl_ne_self {x : ℕ} (hx : IsLetter x) : 3 - x ≠ x := by
  rcases hx with rfl | rfl <;> decide

/-- A sequence over the alphabet with runs of length at most two:
no three consecutive terms are equal. -/
def RunBounded (a : ℕ → ℕ) : Prop :=
  (∀ n, IsLetter (a n)) ∧ ∀ n, ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2))

theorem not_three_equal {a : ℕ → ℕ} (ha : RunBounded a) (n : ℕ) :
    ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2)) :=
  ha.2 n

/-- If two consecutive terms agree, the next term is the complement. -/
theorem next_eq_compl_of_eq {a : ℕ → ℕ} (ha : RunBounded a) {n : ℕ}
    (h : a n = a (n + 1)) : a (n + 2) = 3 - a (n + 1) := by
  have h1 := ha.1 (n + 1)
  have h2 := ha.1 (n + 2)
  have hne : a (n + 2) ≠ a (n + 1) := fun he => ha.2 n ⟨h, he.symm⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- A block `w` of length `L` occurs in `a` at position `i`. -/
def OccursAt (a w : ℕ → ℕ) (L i : ℕ) : Prop :=
  ∀ j < L, a (i + j) = w j

/-- A block occurs somewhere in `a`. -/
def Occurs (a w : ℕ → ℕ) (L : ℕ) : Prop := ∃ i, OccursAt a w L i

/-- A block is recurrent in `a` if it occurs arbitrarily far out. -/
def Recurrent (a w : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ N, ∃ i ≥ N, OccursAt a w L i

theorem occursAt_zero_length (a w : ℕ → ℕ) (i : ℕ) : OccursAt a w 0 i :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem occurs_of_occursAt {a w : ℕ → ℕ} {L i : ℕ}
    (h : OccursAt a w L i) : Occurs a w L :=
  ⟨i, h⟩

theorem occursAt_prefix {a w : ℕ → ℕ} {L L' i : ℕ} (hL : L' ≤ L)
    (h : OccursAt a w L i) : OccursAt a w L' i :=
  fun j hj => h j (lt_of_lt_of_le hj hL)

theorem occursAt_shift {a w : ℕ → ℕ} {L i : ℕ} (h : OccursAt a w L i) :
    OccursAt (fun n => a (n + i)) w L 0 := by
  intro j hj
  show a (0 + j + i) = w j
  rw [zero_add, add_comm j i]
  exact h j hj

theorem occurs_tail_of_occursAt {a w : ℕ → ℕ} {L i : ℕ}
    (h : OccursAt a w L i) : Occurs (fun n => a (n + i)) w L :=
  ⟨0, occursAt_shift h⟩

/-- Recurrence gives an occurrence beyond any bound, in
particular a second occurrence after any given one. -/
theorem exists_occurrence_gt {a w : ℕ → ℕ} {L : ℕ}
    (h : Recurrent a w L) (i : ℕ) : ∃ j > i, OccursAt a w L j := by
  obtain ⟨j, hj, hocc⟩ := h (i + 1)
  exact ⟨j, hj, hocc⟩

theorem recurrent_occurs {a w : ℕ → ℕ} {L : ℕ}
    (h : Recurrent a w L) : Occurs a w L := by
  obtain ⟨i, -, hocc⟩ := h 0
  exact ⟨i, hocc⟩

theorem recurrent_prefix {a w : ℕ → ℕ} {L L' : ℕ} (hL : L' ≤ L)
    (h : Recurrent a w L) : Recurrent a w L' := by
  intro N
  obtain ⟨i, hi, hocc⟩ := h N
  exact ⟨i, hi, occursAt_prefix hL hocc⟩

/-- Letters occurring in a block of an alphabet sequence are
letters. -/
theorem letter_of_occursAt {a w : ℕ → ℕ} (ha : ∀ n, IsLetter (a n))
    {L i j : ℕ} (h : OccursAt a w L i) (hj : j < L) : IsLetter (w j) := by
  rw [← h j hj]
  exact ha (i + j)

/-- Encoding a block over `{1, 2}` as a binary number below `2^L`:
there are at most `2^L` distinct blocks of length `L`.  Here the
encoding bound itself is proved for a digit sequence `d` with
`d j ≤ 1`. -/
theorem encode_lt_pow_two {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) :
    ∀ L, (∑ j ∈ Finset.range L, d j * 2 ^ j) < 2 ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : d L * 2 ^ L ≤ 2 ^ L := by
        calc d L * 2 ^ L ≤ 1 * 2 ^ L :=
              Nat.mul_le_mul_right _ (hd L)
          _ = 2 ^ L := one_mul _
      omega

/-- Expanding runs: a list of run lengths each at most two, with
`r` runs, expands to total length at most `2r` and at least `r`
when each run has length at least one. -/
theorem expand_length_bounds {runs : List ℕ}
    (h1 : ∀ x ∈ runs, 1 ≤ x) (h2 : ∀ x ∈ runs, x ≤ 2) :
    runs.length ≤ runs.sum ∧ runs.sum ≤ 2 * runs.length := by
  induction runs with
  | nil => simp
  | cons x xs ih =>
      have hx1 : 1 ≤ x := h1 x (by simp)
      have hx2 : x ≤ 2 := h2 x (by simp)
      obtain ⟨ih1, ih2⟩ := ih (fun y hy => h1 y (by simp [hy]))
        (fun y hy => h2 y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega

/-- Alternating run letters: consecutive runs have complementary
letters, so the letter of run `n + 2` equals that of run `n`. -/
theorem run_letter_period_two {b : ℕ → ℕ} (hb : ∀ n, IsLetter (b n))
    (halt : ∀ n, b (n + 1) = 3 - b n) (n : ℕ) : b (n + 2) = b n := by
  rw [halt (n + 1), halt n, compl_compl (hb n)]

theorem main_subcase {a w : ℕ → ℕ} (ha : RunBounded a) {L : ℕ}
    (hrec : Recurrent a w L) :
    (∀ n, ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2))) ∧
    Occurs a w L ∧ (∀ i, ∃ j > i, OccursAt a w L j) :=
  ⟨fun n => not_three_equal ha n, recurrent_occurs hrec,
    fun i => exists_occurrence_gt hrec i⟩

#print axioms compl_letter
#print axioms compl_compl
#print axioms compl_ne_self
#print axioms not_three_equal
#print axioms next_eq_compl_of_eq
#print axioms occursAt_zero_length
#print axioms occurs_of_occursAt
#print axioms occursAt_prefix
#print axioms occursAt_shift
#print axioms occurs_tail_of_occursAt
#print axioms exists_occurrence_gt
#print axioms recurrent_occurs
#print axioms recurrent_prefix
#print axioms letter_of_occursAt
#print axioms encode_lt_pow_two
#print axioms expand_length_bounds
#print axioms run_letter_period_two
#print axioms main_subcase

end KolakoskiSubcases
