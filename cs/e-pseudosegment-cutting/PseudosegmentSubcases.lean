import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `e-pseudosegment-cutting`, under own
explicit definitions.  The posed question -- cutting `n` circles
into pseudosegments (arcs, any two of which meet at most once),
catalogue known `Ω(n^{4/3})` cuts are sometimes needed and
`O(n^{13/9+ε})` always suffice -- is untouched.  What is proved
here is only the elementary calculus around it: pair and incidence
counts, the separation condition forced by two intersection points
of a pair of circles, the resulting linear lower bound `2n - 1`
pieces (far below `n^{4/3}`), the quadratic bound from cutting at
every intersection point, and the exponent arithmetic.
-/

namespace PseudosegmentSubcases

open Finset

variable {n : ℕ}

/-- Pieces obtained by making `k` cuts in a closed curve: no cut
leaves one piece, `k ≥ 1` cuts give `k` pieces. -/
def piecesOfCuts (k : ℕ) : ℕ := max k 1

theorem piecesOfCuts_zero : piecesOfCuts 0 = 1 := rfl

theorem piecesOfCuts_pos (k : ℕ) : 1 ≤ piecesOfCuts k :=
  le_max_right k 1

theorem piecesOfCuts_of_pos {k : ℕ} (hk : 1 ≤ k) :
    piecesOfCuts k = k :=
  max_eq_left hk

theorem piecesOfCuts_le (k : ℕ) : piecesOfCuts k ≤ k + 1 := by
  unfold piecesOfCuts
  omega

/-- Two distinct points assigned to different pieces force at
least two pieces.  This is the separation shadow: if the two
intersection points of circles `i, j` lie in different pieces of
circle `i`, then circle `i` has at least two pieces. -/
theorem two_le_card_of_separated {α β : Type*} [Fintype β]
    (piece : α → β) {x y : α} (h : piece x ≠ piece y) :
    2 ≤ Fintype.card β := by
  classical
  have h1 : ({piece x, piece y} : Finset β).card = 2 :=
    Finset.card_pair h
  have h2 : ({piece x, piece y} : Finset β).card ≤ Fintype.card β := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- Number of unordered pairs of circles, doubled. -/
theorem two_mul_choose_two (n : ℕ) :
    2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one]
    have hev : Even ((m + 1) * m) := by
      rw [mul_comm]; exact Nat.even_mul_succ_self m
    obtain ⟨k, hk⟩ := hev
    omega

/-- Total intersection incidences when every pair of circles meets
in two points: each of the `n` circles carries `2 * (n - 1)`
points. -/
theorem total_incidences (n : ℕ) :
    ∑ _i : Fin n, 2 * (n - 1) = 2 * (n * (n - 1)) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Distinct intersection points when every pair meets twice:
`2 * C(n,2) = n * (n - 1)`. -/
theorem total_points (n : ℕ) :
    2 * Nat.choose n 2 = n * (n - 1) :=
  two_mul_choose_two n

/-- At most one circle can stay (nearly) uncut: if every pair of
circles has its two intersection points separated on at least one
of the two circles, so that for every pair at least one side has
at least two pieces, then at most one circle has at most one
piece. -/
theorem card_le_one_of_pairwise {p : Fin n → ℕ}
    (h : ∀ i j : Fin n, i ≠ j → 2 ≤ p i ∨ 2 ≤ p j) :
    (univ.filter (fun i => p i ≤ 1)).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, j, hj, hij⟩ :=
    Finset.one_lt_card.mp hcon
  rw [Finset.mem_filter] at hi hj
  rcases h i j hij with h2 | h2 <;> omega

/-- Linear lower bound shadow: under the pairwise separation
condition, with every circle contributing at least one piece, the
total number of pieces is at least `2 * n - 1`.  (The posed
problem needs `Ω(n^{4/3})` in the worst case; this is far weaker
and holds for every family.) -/
theorem total_pieces_ge {p : Fin n → ℕ} (hn : 1 ≤ n)
    (hpos : ∀ i, 1 ≤ p i)
    (h : ∀ i j : Fin n, i ≠ j → 2 ≤ p i ∨ 2 ≤ p j) :
    2 * n - 1 ≤ ∑ i, p i := by
  classical
  have hcard : n - 1 ≤ (univ.filter (fun i => 2 ≤ p i)).card := by
    have h1 := card_le_one_of_pairwise (p := p) h
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun i => p i ≤ 1)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hSeq : univ.filter (fun i => ¬ p i ≤ 1) =
        univ.filter (fun i => 2 ≤ p i) := by
      apply Finset.filter_congr
      intro i _
      omega
    rw [hSeq] at hsplit
    omega
  have hsum : n + (univ.filter (fun i => 2 ≤ p i)).card ≤ ∑ i, p i := by
    have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun i => 2 ≤ p i) p
    have hSsum : 2 * (univ.filter (fun i => 2 ≤ p i)).card ≤
        ∑ i ∈ univ.filter (fun i => 2 ≤ p i), p i := by
      calc 2 * (univ.filter (fun i => 2 ≤ p i)).card
          = ∑ _i ∈ univ.filter (fun i => 2 ≤ p i), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ univ.filter (fun i => 2 ≤ p i), p i := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_filter] at hi
            exact hi.2
    have hnot : (univ.filter (fun i => ¬ 2 ≤ p i)).card ≤
        ∑ i ∈ univ.filter (fun i => ¬ 2 ≤ p i), p i := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro i _
      exact hpos i
    have hcard2 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun i => 2 ≤ p i)
    rw [Finset.card_univ, Fintype.card_fin] at hcard2
    omega
  omega

/-- Capacity shadow: if the pieces of one circle each contain at
most one intersection point from each other circle (capacity
`n - 1` points per piece) and the circle carries `2 * (n - 1)`
points, then it has at least two pieces, for `n ≥ 2`. -/
theorem two_le_pieces_of_capacity {p : ℕ} (hn : 2 ≤ n)
    (hcap : 2 * (n - 1) ≤ p * (n - 1)) : 2 ≤ p := by
  have hpos : 0 < n - 1 := by omega
  exact Nat.le_of_mul_le_mul_right hcap hpos

/-- Cutting at every intersection point: at most `2 * (n - 1)`
pieces per circle, `2 * n * (n - 1)` in total, a quadratic upper
shadow. -/
theorem total_pieces_le_of_cut_all {p : Fin n → ℕ}
    (h : ∀ i, p i ≤ 2 * (n - 1)) :
    ∑ i, p i ≤ 2 * n * (n - 1) := by
  calc ∑ i, p i ≤ ∑ _i : Fin n, 2 * (n - 1) :=
        Finset.sum_le_sum fun i _ => h i
    _ = 2 * (n * (n - 1)) := total_incidences n
    _ = 2 * n * (n - 1) := by ring

theorem quadratic_bound (n : ℕ) : 2 * n * (n - 1) ≤ 2 * n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.zero_le m]

/-- Piece-pair counting shadow: distinct intersection points
determine distinct unordered pairs of pieces (two points on the
same pair of pieces would be a double meeting), so
`n * (n - 1) ≤ C(P, 2)` for `P` total pieces; in doubled form
this forces `n ≤ P` for `n ≥ 2`.  Weaker than `total_pieces_ge`. -/
theorem le_pieces_of_pair_count {P : ℕ} (hn : 2 ≤ n)
    (h : 2 * (n * (n - 1)) ≤ P * (P - 1)) : n ≤ P := by
  by_contra hcon
  push Not at hcon
  have hP : P ≤ n - 1 := by omega
  have h1 : P * (P - 1) ≤ (n - 1) * (n - 2) := by
    apply Nat.mul_le_mul hP
    omega
  have h2 : (n - 1) * (n - 2) < 2 * (n * (n - 1)) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 : 2 + a - 1 = a + 1 := by omega
    have e2 : 2 + a - 2 = a := by omega
    rw [e1, e2]
    nlinarith [Nat.zero_le a]
  omega

/-- Exponent arithmetic: the catalogue lower exponent `4/3` is
below the upper exponent `13/9`, with gap `1/9`. -/
theorem exponent_gap : (4 : ℚ) / 3 < 13 / 9 ∧
    (13 : ℚ) / 9 - 4 / 3 = 1 / 9 := by
  constructor <;> norm_num

/-- Integer shadow of the exponent comparison: raising to the
ninth power, `n^{12} ≤ n^{13}`. -/
theorem scale_window (n : ℕ) : n ^ 12 ≤ n ^ 13 := by
  cases n with
  | zero => simp
  | succ m =>
    exact Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Total pieces versus total cuts: each circle contributes at
most one piece more than its number of cuts. -/
theorem total_pieces_le_cuts_add {c : Fin n → ℕ} :
    ∑ i, piecesOfCuts (c i) ≤ (∑ i, c i) + n := by
  calc ∑ i, piecesOfCuts (c i) ≤ ∑ i, (c i + 1) :=
        Finset.sum_le_sum fun i _ => piecesOfCuts_le (c i)
    _ = (∑ i, c i) + n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]

theorem main_subcase {p : Fin n → ℕ} (hn : 2 ≤ n)
    (hpos : ∀ i, 1 ≤ p i)
    (h : ∀ i j : Fin n, i ≠ j → 2 ≤ p i ∨ 2 ≤ p j)
    (hcut : ∀ i, p i ≤ 2 * (n - 1)) :
    2 * n - 1 ≤ ∑ i, p i ∧ ∑ i, p i ≤ 2 * n ^ 2 := by
  refine ⟨total_pieces_ge (by omega) hpos h, ?_⟩
  exact le_trans (total_pieces_le_of_cut_all hcut) (quadratic_bound n)

#print axioms piecesOfCuts_zero
#print axioms piecesOfCuts_pos
#print axioms piecesOfCuts_of_pos
#print axioms piecesOfCuts_le
#print axioms two_le_card_of_separated
#print axioms two_mul_choose_two
#print axioms total_incidences
#print axioms total_points
#print axioms card_le_one_of_pairwise
#print axioms total_pieces_ge
#print axioms two_le_pieces_of_capacity
#print axioms total_pieces_le_of_cut_all
#print axioms quadratic_bound
#print axioms le_pieces_of_pair_count
#print axioms exponent_gap
#print axioms scale_window
#print axioms total_pieces_le_cuts_add
#print axioms main_subcase

end PseudosegmentSubcases
