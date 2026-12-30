import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
Non-progress subcases for `e-topp16-polygonizations`
(counting simple polygonizations of a planar point set in
polynomial time, or #P-hardness; catalogue known `n ^ O(√n)`
algorithm).

Own explicit definitions only: a polygonization is shadowed by an
ordering (permutation) of `n` labelled points, reversal of an
ordering as list reversal, segment midpoints in `ℝ × ℝ`, and the
pair/diagonal counts of an `n`-cycle.  Proved here are only
elementary shadows: there are `Nat.factorial n` orderings, so any family of
polygonizations counted among orderings has at most `Nat.factorial n` members;
reversal is an involution preserving length, nodup and the
underlying multiset of vertices; the number of unordered vertex
pairs is `n.choose 2` with `2 * n.choose 2 = n * (n - 1)`, and the
diagonal count `n * (n - 3) / 2` satisfies the matching doubling
identity; factorial growth bounds `2 ^ (n - 1) ≤ Nat.factorial n ≤ n ^ n`;
segment midpoints are symmetric, lie between the endpoints
coordinatewise, and the diagonals of a parallelogram bisect each
other (the crossing-diagonals shadow).  No counting algorithm and
no hardness result is proved; the posed target is untouched.
-/

namespace PolygonizationSubcases

/-- Number of orderings of `n` labelled points. -/
theorem card_orders (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Any family of polygonizations, counted among orderings of the
points, has at most `Nat.factorial n` members. -/
theorem card_family_le (n : ℕ)
    (S : Finset (Equiv.Perm (Fin n))) : S.card ≤ Nat.factorial n := by
  have h := Finset.card_le_univ S
  rwa [card_orders] at h

/-- Reversal of an ordering is an involution. -/
theorem reverse_reverse {α : Type*} (l : List α) :
    l.reverse.reverse = l :=
  List.reverse_reverse l

/-- Reversal preserves the number of vertices. -/
theorem reverse_length {α : Type*} (l : List α) :
    l.reverse.length = l.length :=
  List.length_reverse

/-- Reversal preserves distinctness of vertices. -/
theorem reverse_nodup {α : Type*} {l : List α} (h : l.Nodup) :
    l.reverse.Nodup :=
  List.nodup_reverse.mpr h

/-- Reversal uses exactly the same vertices. -/
theorem reverse_perm {α : Type*} (l : List α) : List.Perm l.reverse l :=
  List.reverse_perm l

/-- Doubling identity for the unordered-pair count. -/
theorem two_mul_choose_two (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
  omega

/-- The pair count is at most `n ^ 2`: checking every pair of
segments is a quadratic-size shadow. -/
theorem choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  have h := two_mul_choose_two n
  have h2 : 2 * n.choose 2 ≤ 2 * n ^ 2 := by
    rw [h, pow_two]
    calc n * (n - 1) ≤ n * n :=
          Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ ≤ 2 * (n * n) := by omega
  omega

/-- Diagonal count of an `n`-gon, own explicit definition. -/
def diagCount (n : ℕ) : ℕ := n * (n - 3) / 2

/-- Doubling identity for the diagonal count. -/
theorem two_mul_diagCount (n : ℕ) :
    2 * diagCount n = n * (n - 3) := by
  unfold diagCount
  rcases n with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have h : (m + 3) * (m + 3 - 3) = (m + 3) * m := by simp
    rw [h]
    rcases Nat.even_mul_succ_self m with ⟨k, hk⟩
    -- (m+3)*m = m*(m+1) + 2m, and m*(m+1) is even
    have h2 : (m + 3) * m = m * (m + 1) + 2 * m := by ring
    omega

/-- Factorial lower growth bound, shifted form. -/
theorem two_pow_le_factorial_succ (n : ℕ) :
    2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
      rw [Nat.factorial_succ, pow_succ]
      calc 2 ^ m * 2 ≤ Nat.factorial (m + 1) * 2 :=
            Nat.mul_le_mul_right 2 ih
        _ ≤ Nat.factorial (m + 1) * (m + 1 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (m + 1 + 1) * Nat.factorial (m + 1) := by ring

/-- Factorial lower growth bound. -/
theorem two_pow_pred_le_factorial (n : ℕ) :
    2 ^ (n - 1) ≤ Nat.factorial n := by
  rcases n with _ | m
  · decide
  · simpa using two_pow_le_factorial_succ m

/-- Factorial upper growth bound. -/
theorem factorial_le_pow (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  rcases n with _ | m
  · decide
  · exact Nat.factorial_le_pow (m + 1)

/-- Segment midpoint in the plane, own explicit definition. -/
noncomputable def midpoint (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- Midpoints are symmetric in the endpoints. -/
theorem midpoint_comm (p q : ℝ × ℝ) :
    midpoint p q = midpoint q p := by
  unfold midpoint
  congr 1 <;> ring

/-- The midpoint's first coordinate lies between the endpoints'. -/
theorem midpoint_fst_between (p q : ℝ × ℝ) :
    min p.1 q.1 ≤ (midpoint p q).1 ∧ (midpoint p q).1 ≤ max p.1 q.1 := by
  unfold midpoint
  constructor <;> simp only [] <;> linarith [min_le_left p.1 q.1,
    min_le_right p.1 q.1, le_max_left p.1 q.1, le_max_right p.1 q.1]

/-- The diagonals of a parallelogram bisect each other: if
`a + c = b + d` coordinatewise then the two diagonal midpoints
coincide (crossing-diagonals shadow). -/
theorem diagonals_bisect {a b c d : ℝ × ℝ}
    (h1 : a.1 + c.1 = b.1 + d.1) (h2 : a.2 + c.2 = b.2 + d.2) :
    midpoint a c = midpoint b d := by
  unfold midpoint
  congr 1 <;> linarith

/-- Combined shadow: ordering-count bound, pair and diagonal
doubling identities, and factorial growth. -/
theorem main_subcase (n : ℕ) (S : Finset (Equiv.Perm (Fin n))) :
    S.card ≤ Nat.factorial n ∧ 2 * n.choose 2 = n * (n - 1) ∧
      2 * diagCount n = n * (n - 3) ∧
      2 ^ (n - 1) ≤ Nat.factorial n ∧ Nat.factorial n ≤ n ^ n :=
  ⟨card_family_le n S, two_mul_choose_two n, two_mul_diagCount n,
    two_pow_pred_le_factorial n, factorial_le_pow n⟩

#print axioms card_orders
#print axioms card_family_le
#print axioms reverse_reverse
#print axioms reverse_length
#print axioms reverse_nodup
#print axioms reverse_perm
#print axioms two_mul_choose_two
#print axioms choose_two_le_sq
#print axioms two_mul_diagCount
#print axioms two_pow_le_factorial_succ
#print axioms two_pow_pred_le_factorial
#print axioms factorial_le_pow
#print axioms midpoint_comm
#print axioms midpoint_fst_between
#print axioms diagonals_bisect
#print axioms main_subcase

end PolygonizationSubcases
