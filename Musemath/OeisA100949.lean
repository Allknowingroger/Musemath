import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Left to Solve step oeis-a100949.R1.H1

OEIS A100949: `a n` is the number of partitions
of `n` into a prime and a semiprime.  This file
proves hypothesis `H1` of reduction
`oeis-a100949.R1`: for every `n ≤ 50` with
`10 < n`, `0 < a n`.  Hypothesis `H2`, covering
every `n > 50`, is not proved here.

Problem page: https://lefttosolve.com/p/oeis-a100949.R1.H1
Source sequence: https://oeis.org/A100949
Exact formal statement verified 2026-12-09 from
the problem page and the upstream statement and
reduction definitions (definition lines only):
`IsSemiprime m` is
`ArithmeticFunction.cardFactors m = 2` and
`a n` is the cardinality of the primes `p < n`
with `IsSemiprime (n - p)`, in
`statements/oeis-a100949.lean` (blob `4347eb3e`),
and `H1` is the statement above in
`reductions/oeis-a100949.R1.lean` (blob
`e8611c74`, no `sorry` in the reduction; the
definitions do not depend on any `sorry` — only
the upstream statement file's own `main` is
`sorry`-proved).

Proof: for each `11 ≤ n ≤ 50` an explicit prime
`p < n` is exhibited with `n - p` a product of
two primes, so `cardFactors (n - p) = 1 + 1 = 2`
by `ArithmeticFunction.cardFactors_mul`; hence
`p` lies in the filtered finset defining `a n`
and its cardinality is positive.

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @Hashflower (2026-11-30,
upstream PR #113986, closed/merged), with
`proofs/oeis-a100949.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `e2d677d8`, metadata only).  No upstream
proof or pull request body was read, and no code
was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.
-/

namespace Musemath.OeisA100949

/-- Replicating `OMA.S_oeis_a100949.IsSemiprime` exactly. -/
def IsSemiprime (m : ℕ) : Prop :=
  ArithmeticFunction.cardFactors m = 2

-- Replicating `OMA.S_oeis_a100949.a` exactly
-- (the filter's decidability instance is classical
-- here; the cardinality does not depend on it).
open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun p =>
    p.Prime ∧ IsSemiprime (n - p)).card

private lemma isSemiprime_mul {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) :
    IsSemiprime (q * r) := by
  unfold IsSemiprime
  rw [ArithmeticFunction.cardFactors_mul
      hq.ne_zero hr.ne_zero,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hq,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hr]

private lemma pos_of_witness {n p : ℕ} (hp : p < n)
    (hprime : p.Prime)
    (hsemi : IsSemiprime (n - p)) : 0 < a n := by
  rw [a, Finset.card_pos]
  refine ⟨p, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hp, hprime, hsemi⟩

private theorem h1 : ∀ n : ℕ, n ≤ 50 →
    (10 < n → 0 < a n) := by
  intro n hn50 hn10
  interval_cases n
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 3) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 3) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 5) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 13) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 11) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (5 * 7) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 5) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 19) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 7) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 13) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 17) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 2) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 23) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 3) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (2 * 23) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)
  · exact pos_of_witness (p := 11) (by norm_num) (by norm_num) (by
      have h : IsSemiprime (3 * 13) :=
        isSemiprime_mul (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h)

theorem main : ∀ n : ℕ, n ≤ 50 →
    (10 < n → 0 < a n) :=
  h1

end Musemath.OeisA100949
