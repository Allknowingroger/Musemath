import OMAReductions.R_oeis_a234808_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases

-- Step oeis-a234808.R1.H2: hypothesis H2 of reduction oeis-a234808.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the problem
-- brief reporting this target already solved by @faddat via
-- lefttosolve2/open-math-agents PR #206751 (closed, merged
-- 2026-12-06), with proofs/oeis-a234808.R1.H2.lean present on
-- upstream main; PR #205754 and batch PR #197957 for this target
-- are also open (titles/state only). Disclosure: the reduction
-- file itself contains a lemma `h2_true : H2`; only its
-- declaration line and the H1/H2 definitions were read, not its
-- proof. No upstream proof or pull request body was read or
-- copied; this is our own proof.
--
-- H2 := ∀ n : ℕ, (n = 1 ∨ n = 8) →
--   (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧
--     (k + Nat.totient (n - k)).Prime ∧
--     (2 * n - (k + Nat.totient (n - k))).Prime)
--
-- Proof: for n = 1 the range 0 < k < 1 is empty. For n = 8 the
-- seven cases k = 1, …, 7 give k + φ(8 - k) = 7, 4, 7, 6, 7, 7, 8;
-- where that is prime the complementary value is 9, not prime.
-- Each concrete case is closed by kernel `decide`.

namespace OeisA234808H2

/-- Hypothesis `H2` of reduction `oeis-a234808.R1`: neither `1`
nor `8` admits an integer `0 < k < n` with both
`k + φ(n - k)` and `2n - (k + φ(n - k))` prime. -/
theorem h2 : ∀ n : ℕ, (n = 1 ∨ n = 8) →
    (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
      (2 * n - (k + Nat.totient (n - k))).Prime) := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk1, -⟩
    omega
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk8, hp, hq⟩
    interval_cases k <;> revert hp hq <;> decide

end OeisA234808H2

theorem OMA.solution : OMA.R_oeis_a234808_R1.H2 :=
  OeisA234808H2.h2
