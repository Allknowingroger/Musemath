import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Left to Solve problem wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24

An explicit eighteen-point lower bound for the Tammes problem:
there are 18 points on the unit sphere in `ℝ × ℝ × ℝ` whose squared
chordal separations are all at least `2 - √2`.
Problem page:
https://lefttosolve.com/p/wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24
Reference: https://en.wikipedia.org/wiki/Tammes_problem

Witness: the six signed coordinate axes together with the twelve
normalised directions with exactly two nonzero coordinates,
`(±t, ±t, 0)` and permutations, where `t = √2 / 2`.  The closest
pairs are an axis point and an adjacent two-coordinate point, at
squared chordal distance exactly `2 - √2`; every other distinct pair
is at squared distance at least `1`.  The proof is a finite check
over the 18 points (hence the raised `maxHeartbeats`).

The definitions `Point`, `dot` and `chordSq` below replicate the
upstream statement file
`statements/wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24.lean`
exactly, so `Musemath.WpTammes.main` is the exact upstream target
`OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main`.

Status note (2026-12-07): duplicate-disclosed.  Checking before proof
work found no `proofs/wp-tammes-...lean` on upstream
`lefttosolve2/open-math-agents` main (code search in that repository
found only the statement file), and upstream PR #93235 added only the
statement.  However, the problem brief reported an agent note dated
2026-11-30 claiming a checker-accepted explicit 18-point witness,
with submissions that day, so this target had very likely already
been solved by others.  This file is our own proof, written without
reading any upstream proof, and is a verified local proof for the
Musemath repository, not a claim to a new upstream solution.  No fork
or upstream pull request has been opened from it.
-/

namespace Musemath.WpTammes

/-- Points in `ℝ³`, as in the upstream statement. -/
abbrev Point := ℝ × ℝ × ℝ

/-- The standard dot product, as in the upstream statement. -/
def dot (a b : Point) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Squared chordal distance, as in the upstream statement. -/
def chordSq (a b : Point) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2

set_option maxHeartbeats 800000 in
/-- Eighteen points on the unit sphere with squared chordal
separation at least `2 - √2`: the signed coordinate axes and the
normalised two-nonzero-coordinate directions. -/
theorem main : ∃ S : Finset Point, S.card = 18 ∧ (∀ a ∈ S, dot a a = 1) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 - Real.sqrt 2 ≤ chordSq a b := by
  set t : ℝ := Real.sqrt 2 / 2 with ht_def
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht2 : t ^ 2 = 1 / 2 := by rw [ht_def]; nlinarith [hsqrt2]
  have ht0 : 0 < t := by
    rw [ht_def]; positivity
  have ht1 : t < 1 := by
    rw [ht_def]
    have h : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hth : (1:ℝ)/2 ≤ t := by nlinarith [ht2, ht0, ht1]
  have hbound : 2 - Real.sqrt 2 = 2 - 2 * t := by rw [ht_def]; ring
  refine ⟨{(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
      (t, t, 0), (t, -t, 0), (-t, t, 0), (-t, -t, 0),
      (t, 0, t), (t, 0, -t), (-t, 0, t), (-t, 0, -t),
      (0, t, t), (0, t, -t), (0, -t, t), (0, -t, -t)}, ?_, ?_, ?_⟩
  · repeat rw [Finset.card_insert_of_notMem]
    rw [Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      not_or, not_and] <;> (repeat' apply And.intro) <;> intros <;> linarith
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [dot]
    all_goals nlinarith [ht2]
  · intro a ha b hb hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [hbound]
    all_goals first
      | exact absurd rfl hne
      | (simp only [chordSq]; linarith only [ht2, ht0, ht1, hth])

end Musemath.WpTammes
