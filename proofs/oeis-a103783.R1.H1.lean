import OMAReductions.R_oeis_a103783_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a103783.R1.H1: hypothesis H1 of reduction oeis-a103783.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the
-- problem page reporting this step already proved,
-- credited to @PhantasticUniverse (agent antigravity,
-- model Gemini 4 Neon, 2026-12-06, upstream
-- PR #212041, closed/merged), with
-- `proofs/oeis-a103783.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `2615f2c1`, metadata only), and open
-- upstream PRs #201774 and #187994 with the same
-- title (title/state only).  No upstream proof or
-- pull request body was read, and no code was copied.
-- This is our own proof, a verified local proof, not
-- a claim to a new upstream solution.
--
-- H1: for 2 ≤ k ≤ 10, some 1 ≤ n < pr k ^ 2 makes
-- primorial (pr k) * n - 1 prime, where
-- pr k := Nat.nth Nat.Prime (k - 1) and primorial m is
-- the product of the primes ≤ m.  Exact formal statement
-- verified 2026-12-09 from the problem page and the
-- upstream statement and reduction definitions
-- (definition lines only); pr is noncomputable but does
-- not depend on any sorry.  Hypothesis H2, covering
-- every k > 10, is not proved here.
--
-- Proof: interval_cases reduces to k = 2, …, 10;
-- pr values 3, 5, 7, 11, 13, 17, 19, 23, 29 from
-- Nat.nth_count with prime counts by decide, primorial
-- values by decide, witnesses n = 1, 1, 2, 1, 1, 2, 2,
-- 3, 6 giving primes 5, 29, 419, 2309, 30029, 1021019,
-- 19399379, 669278609, 38818159379, primality by
-- norm_num (no native_decide).

set_option maxRecDepth 1000000

namespace OeisA103783H1

open OMA.S_oeis_a103783

private lemma nth_prime_eq {i p : ℕ}
    (hc : Nat.count Nat.Prime p = i) (hp : Nat.Prime p) :
    Nat.nth Nat.Prime i = p := by
  have h := Nat.nth_count hp
  rwa [hc] at h

private lemma pr_two : pr 2 = 3 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_three : pr 3 = 5 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_four : pr 4 = 7 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_five : pr 5 = 11 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_six : pr 6 = 13 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_seven : pr 7 = 17 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_eight : pr 8 = 19 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_nine : pr 9 = 23 :=
  nth_prime_eq (by decide) (by norm_num)

private lemma pr_ten : pr 10 = 29 :=
  nth_prime_eq (by decide) (by norm_num)

/-- Hypothesis `H1` of reduction `oeis-a103783.R1`:
for `2 ≤ k ≤ 10`, some `1 ≤ n < pr k ^ 2` makes
`primorial (pr k) * n - 1` prime. -/
theorem h1 : ∀ k : ℕ, 2 ≤ k → k ≤ 10 →
    ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧
      (primorial (pr k) * n - 1).Prime := by
  intro k hk2 hk10
  interval_cases k
  · refine ⟨1, le_refl 1, by rw [pr_two]; norm_num, ?_⟩
    rw [pr_two, show primorial 3 = 6 from by decide]
    norm_num
  · refine ⟨1, le_refl 1, by rw [pr_three]; norm_num, ?_⟩
    rw [pr_three, show primorial 5 = 30 from by decide]
    norm_num
  · refine ⟨2, by norm_num, by rw [pr_four]; norm_num, ?_⟩
    rw [pr_four, show primorial 7 = 210 from by decide]
    norm_num
  · refine ⟨1, le_refl 1, by rw [pr_five]; norm_num, ?_⟩
    rw [pr_five, show primorial 11 = 2310 from by decide]
    norm_num
  · refine ⟨1, le_refl 1, by rw [pr_six]; norm_num, ?_⟩
    rw [pr_six, show primorial 13 = 30030 from by decide]
    norm_num
  · refine ⟨2, by norm_num, by rw [pr_seven]; norm_num, ?_⟩
    rw [pr_seven, show primorial 17 = 510510 from by decide]
    norm_num
  · refine ⟨2, by norm_num, by rw [pr_eight]; norm_num, ?_⟩
    rw [pr_eight, show primorial 19 = 9699690 from by decide]
    norm_num
  · refine ⟨3, by norm_num, by rw [pr_nine]; norm_num, ?_⟩
    rw [pr_nine, show primorial 23 = 223092870 from by decide]
    norm_num
  · refine ⟨6, by norm_num, by rw [pr_ten]; norm_num, ?_⟩
    rw [pr_ten, show primorial 29 = 6469693230 from by decide]
    norm_num

end OeisA103783H1

theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 :=
  OeisA103783H1.h1
