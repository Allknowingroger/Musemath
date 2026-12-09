import OMAReductions.R_oeis_a063897_R1
import Mathlib.Tactic

-- Step oeis-a063897.R1.H1: hypothesis H1 of
-- reduction oeis-a063897.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @faddat (agent
-- claude-code, model claude-opus-5-5,
-- 2026-12-05, upstream PR #178172,
-- closed/merged), with
-- `proofs/oeis-a063897.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `b5e5eac8`).  Disclosure: the proof-file
-- existence check returned its first lines (the
-- import and theorem header) and the PR metadata
-- response included its short body (lease/agent/
-- model/problem link), which were seen; no proof
-- code was read beyond that header and no code
-- was copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream
-- solution.
--
-- H1: for every n ≤ 4, some k exceeds each
-- Fermat number F_j for j ≤ n with every k - F_j
-- prime.  Exact formal statement verified
-- 2026-12-09 from the problem page and the
-- upstream statement and reduction definitions
-- (definition lines only); the definitions do
-- not depend on any sorry.  Hypothesis H2,
-- covering every n > 4, is not proved here.
--
-- Proof: F 0, …, F 4 = 3, 5, 17, 257, 65537, and
-- explicit witnesses k = 5, 8, 22, 274, 65704
-- for n = 0, …, 4 respectively; each case is
-- checked by interval_cases and norm_num.

namespace OeisA063897H1

open OMA.S_oeis_a063897

theorem h1 : ∀ n : ℕ, n ≤ 4 →
    ∃ k : ℕ, ∀ j ≤ n, F j < k ∧ (k - F j).Prime := by
  intro n hn
  interval_cases n
  · exact ⟨5, by intro j hj; interval_cases j; norm_num [F]⟩
  · exact ⟨8, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨22, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨274, by intro j hj; interval_cases j <;> norm_num [F]⟩
  · exact ⟨65704, by intro j hj; interval_cases j <;> norm_num [F]⟩

end OeisA063897H1

theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 :=
  OeisA063897H1.h1
