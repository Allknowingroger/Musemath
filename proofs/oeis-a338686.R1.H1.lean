import OMAReductions.R_oeis_a338686_R1

-- Step oeis-a338686.R1.H1: hypothesis H1 of
-- reduction oeis-a338686.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found
-- the problem page reporting this step already
-- proved, credited to @circular-reference-101
-- (agent claude-code, model claude-sonnet-5-5,
-- 2026-12-07, upstream PR #111031, closed/merged
-- 2026-11-30), with
-- `proofs/oeis-a338686.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents` main
-- (blob `dd619d81`, metadata only).  Disclosure:
-- extracting the reduction definition lines also
-- displayed its trivial glue `main` lines, which
-- were seen; no upstream proof or pull request
-- body was read, and no code was copied.  This is
-- our own proof, a verified local proof, not a
-- claim to a new upstream solution.
--
-- H1: every n with 0 < n ≤ 200 is
-- x^5 + y^2 + z^2 / 7 for some x, y ≥ 1, z ≥ 2
-- (natural-number division, i.e. floor).
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only); there are no custom
-- definitions.  Hypothesis H2, covering every
-- n > 200, is not proved here.
--
-- Proof: interval_cases n gives n = 1, …, 200;
-- for each, an explicit witness triple is
-- exhibited and checked by kernel decide.

namespace OeisA338686H1

theorem h1 : ∀ n : ℕ, n ≤ 200 →
    (0 < n → ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧
      x ^ 5 + y ^ 2 + z ^ 2 / 7 = n) := by
  intro n hn hp
  interval_cases n <;>
    [exact ⟨0, 1, 2, by decide⟩;
      exact ⟨0, 1, 3, by decide⟩;
      exact ⟨0, 1, 4, by decide⟩;
      exact ⟨0, 1, 5, by decide⟩;
      exact ⟨0, 2, 3, by decide⟩;
      exact ⟨0, 1, 6, by decide⟩;
      exact ⟨0, 2, 5, by decide⟩;
      exact ⟨0, 1, 7, by decide⟩;
      exact ⟨0, 2, 6, by decide⟩;
      exact ⟨0, 1, 8, by decide⟩;
      exact ⟨0, 2, 7, by decide⟩;
      exact ⟨0, 1, 9, by decide⟩;
      exact ⟨0, 2, 8, by decide⟩;
      exact ⟨0, 3, 6, by decide⟩;
      exact ⟨0, 1, 10, by decide⟩;
      exact ⟨0, 3, 7, by decide⟩;
      exact ⟨0, 4, 3, by decide⟩;
      exact ⟨0, 1, 11, by decide⟩;
      exact ⟨0, 4, 5, by decide⟩;
      exact ⟨0, 3, 9, by decide⟩;
      exact ⟨0, 1, 12, by decide⟩;
      exact ⟨1, 1, 12, by decide⟩;
      exact ⟨0, 3, 10, by decide⟩;
      exact ⟨0, 2, 12, by decide⟩;
      exact ⟨0, 1, 13, by decide⟩;
      exact ⟨0, 3, 11, by decide⟩;
      exact ⟨0, 4, 9, by decide⟩;
      exact ⟨0, 2, 13, by decide⟩;
      exact ⟨0, 1, 14, by decide⟩;
      exact ⟨0, 4, 10, by decide⟩;
      exact ⟨1, 4, 10, by decide⟩;
      exact ⟨0, 2, 14, by decide⟩;
      exact ⟨0, 1, 15, by decide⟩;
      exact ⟨0, 5, 8, by decide⟩;
      exact ⟨1, 5, 8, by decide⟩;
      exact ⟨0, 2, 15, by decide⟩;
      exact ⟨0, 1, 16, by decide⟩;
      exact ⟨0, 6, 4, by decide⟩;
      exact ⟨0, 5, 10, by decide⟩;
      exact ⟨0, 2, 16, by decide⟩;
      exact ⟨0, 3, 15, by decide⟩;
      exact ⟨0, 1, 17, by decide⟩;
      exact ⟨0, 6, 7, by decide⟩;
      exact ⟨0, 4, 14, by decide⟩;
      exact ⟨0, 2, 17, by decide⟩;
      exact ⟨1, 2, 17, by decide⟩;
      exact ⟨0, 1, 18, by decide⟩;
      exact ⟨0, 4, 15, by decide⟩;
      exact ⟨0, 5, 13, by decide⟩;
      exact ⟨0, 2, 18, by decide⟩;
      exact ⟨0, 7, 4, by decide⟩;
      exact ⟨0, 1, 19, by decide⟩;
      exact ⟨0, 5, 14, by decide⟩;
      exact ⟨0, 7, 6, by decide⟩;
      exact ⟨0, 2, 19, by decide⟩;
      exact ⟨0, 6, 12, by decide⟩;
      exact ⟨0, 4, 17, by decide⟩;
      exact ⟨0, 1, 20, by decide⟩;
      exact ⟨1, 1, 20, by decide⟩;
      exact ⟨0, 3, 19, by decide⟩;
      exact ⟨0, 2, 20, by decide⟩;
      exact ⟨0, 4, 18, by decide⟩;
      exact ⟨0, 7, 10, by decide⟩;
      exact ⟨0, 1, 21, by decide⟩;
      exact ⟨0, 8, 3, by decide⟩;
      exact ⟨0, 3, 20, by decide⟩;
      exact ⟨0, 2, 21, by decide⟩;
      exact ⟨0, 6, 15, by decide⟩;
      exact ⟨0, 7, 12, by decide⟩;
      exact ⟨0, 1, 22, by decide⟩;
      exact ⟨0, 5, 18, by decide⟩;
      exact ⟨0, 3, 21, by decide⟩;
      exact ⟨0, 2, 22, by decide⟩;
      exact ⟨1, 2, 22, by decide⟩;
      exact ⟨0, 8, 9, by decide⟩;
      exact ⟨0, 1, 23, by decide⟩;
      exact ⟨0, 6, 17, by decide⟩;
      exact ⟨0, 3, 22, by decide⟩;
      exact ⟨0, 2, 23, by decide⟩;
      exact ⟨1, 2, 23, by decide⟩;
      exact ⟨0, 7, 15, by decide⟩;
      exact ⟨0, 5, 20, by decide⟩;
      exact ⟨0, 1, 24, by decide⟩;
      exact ⟨0, 3, 23, by decide⟩;
      exact ⟨0, 4, 22, by decide⟩;
      exact ⟨0, 2, 24, by decide⟩;
      exact ⟨0, 6, 19, by decide⟩;
      exact ⟨0, 5, 21, by decide⟩;
      exact ⟨1, 5, 21, by decide⟩;
      exact ⟨0, 1, 25, by decide⟩;
      exact ⟨0, 3, 24, by decide⟩;
      exact ⟨0, 8, 14, by decide⟩;
      exact ⟨0, 2, 25, by decide⟩;
      exact ⟨0, 5, 22, by decide⟩;
      exact ⟨0, 7, 18, by decide⟩;
      exact ⟨0, 8, 15, by decide⟩;
      exact ⟨0, 1, 26, by decide⟩;
      exact ⟨0, 3, 25, by decide⟩;
      exact ⟨0, 6, 21, by decide⟩;
      exact ⟨0, 2, 26, by decide⟩;
      exact ⟨0, 9, 12, by decide⟩;
      exact ⟨0, 10, 4, by decide⟩;
      exact ⟨0, 10, 5, by decide⟩;
      exact ⟨1, 10, 5, by decide⟩;
      exact ⟨0, 1, 27, by decide⟩;
      exact ⟨0, 7, 20, by decide⟩;
      exact ⟨0, 5, 24, by decide⟩;
      exact ⟨0, 2, 27, by decide⟩;
      exact ⟨0, 9, 14, by decide⟩;
      exact ⟨0, 8, 18, by decide⟩;
      exact ⟨0, 6, 23, by decide⟩;
      exact ⟨0, 4, 26, by decide⟩;
      exact ⟨0, 1, 28, by decide⟩;
      exact ⟨0, 5, 25, by decide⟩;
      exact ⟨0, 8, 19, by decide⟩;
      exact ⟨0, 2, 28, by decide⟩;
      exact ⟨0, 9, 16, by decide⟩;
      exact ⟨0, 6, 24, by decide⟩;
      exact ⟨1, 6, 24, by decide⟩;
      exact ⟨0, 4, 27, by decide⟩;
      exact ⟨0, 1, 29, by decide⟩;
      exact ⟨0, 9, 17, by decide⟩;
      exact ⟨0, 11, 4, by decide⟩;
      exact ⟨0, 2, 29, by decide⟩;
      exact ⟨0, 6, 25, by decide⟩;
      exact ⟨0, 11, 6, by decide⟩;
      exact ⟨0, 8, 21, by decide⟩;
      exact ⟨0, 4, 28, by decide⟩;
      exact ⟨0, 1, 30, by decide⟩;
      exact ⟨0, 11, 8, by decide⟩;
      exact ⟨0, 7, 24, by decide⟩;
      exact ⟨0, 2, 30, by decide⟩;
      exact ⟨0, 8, 22, by decide⟩;
      exact ⟨1, 8, 22, by decide⟩;
      exact ⟨0, 11, 10, by decide⟩;
      exact ⟨0, 4, 29, by decide⟩;
      exact ⟨0, 3, 30, by decide⟩;
      exact ⟨0, 1, 31, by decide⟩;
      exact ⟨0, 8, 23, by decide⟩;
      exact ⟨0, 6, 27, by decide⟩;
      exact ⟨0, 2, 31, by decide⟩;
      exact ⟨1, 2, 31, by decide⟩;
      exact ⟨2, 6, 23, by decide⟩;
      exact ⟨0, 4, 30, by decide⟩;
      exact ⟨0, 5, 29, by decide⟩;
      exact ⟨0, 3, 31, by decide⟩;
      exact ⟨0, 1, 32, by decide⟩;
      exact ⟨0, 6, 28, by decide⟩;
      exact ⟨0, 11, 14, by decide⟩;
      exact ⟨0, 2, 32, by decide⟩;
      exact ⟨0, 10, 19, by decide⟩;
      exact ⟨1, 10, 19, by decide⟩;
      exact ⟨0, 4, 31, by decide⟩;
      exact ⟨1, 4, 31, by decide⟩;
      exact ⟨0, 3, 32, by decide⟩;
      exact ⟨0, 1, 33, by decide⟩;
      exact ⟨0, 10, 20, by decide⟩;
      exact ⟨0, 12, 10, by decide⟩;
      exact ⟨0, 2, 33, by decide⟩;
      exact ⟨0, 8, 26, by decide⟩;
      exact ⟨0, 7, 28, by decide⟩;
      exact ⟨0, 4, 32, by decide⟩;
      exact ⟨0, 9, 24, by decide⟩;
      exact ⟨0, 3, 33, by decide⟩;
      exact ⟨1, 3, 33, by decide⟩;
      exact ⟨0, 1, 34, by decide⟩;
      exact ⟨0, 11, 18, by decide⟩;
      exact ⟨0, 8, 27, by decide⟩;
      exact ⟨0, 2, 34, by decide⟩;
      exact ⟨0, 9, 25, by decide⟩;
      exact ⟨0, 4, 33, by decide⟩;
      exact ⟨0, 11, 19, by decide⟩;
      exact ⟨0, 6, 31, by decide⟩;
      exact ⟨0, 3, 34, by decide⟩;
      exact ⟨0, 10, 23, by decide⟩;
      exact ⟨0, 1, 35, by decide⟩;
      exact ⟨0, 7, 30, by decide⟩;
      exact ⟨0, 11, 20, by decide⟩;
      exact ⟨0, 2, 35, by decide⟩;
      exact ⟨0, 5, 33, by decide⟩;
      exact ⟨0, 4, 34, by decide⟩;
      exact ⟨0, 6, 32, by decide⟩;
      exact ⟨0, 13, 10, by decide⟩;
      exact ⟨0, 3, 35, by decide⟩;
      exact ⟨0, 9, 27, by decide⟩;
      exact ⟨0, 1, 36, by decide⟩;
      exact ⟨1, 1, 36, by decide⟩;
      exact ⟨2, 1, 33, by decide⟩;
      exact ⟨0, 2, 36, by decide⟩;
      exact ⟨0, 5, 34, by decide⟩;
      exact ⟨0, 4, 35, by decide⟩;
      exact ⟨0, 8, 30, by decide⟩;
      exact ⟨0, 9, 28, by decide⟩;
      exact ⟨0, 3, 36, by decide⟩;
      exact ⟨0, 7, 32, by decide⟩;
      exact ⟨0, 1, 37, by decide⟩;
      exact ⟨0, 13, 14, by decide⟩;
      exact ⟨0, 14, 4, by decide⟩;
      exact ⟨0, 2, 37, by decide⟩;
      exact ⟨0, 5, 35, by decide⟩]

end OeisA338686H1

theorem OMA.solution : OMA.R_oeis_a338686_R1.H1 :=
  OeisA338686H1.h1
