import OMAReductions.R_oeis_a052999_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a052999.R1.H1: hypothesis H1 of
-- reduction oeis-a052999.R1
-- Credit: @Allknowingroger
--

-- -- # Left to Solve step oeis-a052999.R1.H1
-- This file proves hypothesis `H1` of reduction
-- `oeis-a052999.R1`: for every `n` with `4 < n
-- ≤ 22` there is a prime `q ≠ prime n` with the
-- same nonzero digits as `prime n`, where
-- `prime n` is the `n`-th prime and
-- `sameNonzeroDigits p q` says the nonzero
-- decimal digits of `p` and `q` are
-- permutations of each other. The other
-- hypotheses of the reduction (`H2` and `H3`,
-- the same statement for `22 < n`, split by the
-- number of nonzero digits) are not proved
-- here.
-- Problem page:
-- https://lefttosolve.com/p/oeis-a052999.R1.H1
-- Source sequence: https://oeis.org/A052999
-- Exact formal statement and definitions
-- verified 2026-12-09 from upstream
-- statement/reduction definition lines: `prime
-- n := Nat.nth Nat.Prime (n - 1)`,
-- `nonzeroDigits n := (Nat.digits 10 n).filter
-- (fun d => d ≠ 0)`, `sameNonzeroDigits p q :=
-- (nonzeroDigits p).Perm (nonzeroDigits q)`,
-- and `H1` is `∀ n : ℕ, 4 < n → n ≤ 22 → ∃ q :
-- ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits
-- (prime n) q` (statement `sorry` count 1, only
-- statement `main`; reductions `sorry` count
-- 0).
-- Proof: explicit witnesses `q = 101, 31, 71,
-- 109, 2003, 200009, 13, 73, 401, 4003, 4007,
-- 503, 509, 601, 607, 17, 37, 97` for `n = 5,
-- …, 22` (so `prime n = 11, 13, …, 79`), found
-- by direct search; the values of `prime n` are
-- identified by counting primes below them
-- (`Nat.nth_count`), primality of each `q` is
-- by `norm_num`, and the digit permutations are
-- checked directly. The largest witness is
-- needed for `prime 10 = 29`, whose nonzero
-- digits `{2, 9}` next occur in the prime
-- `200009`.
-- Duplicate status:
-- `proofs/oeis-a052999.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 217 chars,
-- `sorry` count 0), PR #212781 closed by
-- @faddat and PR #111688 closed by @wispiANt,
-- with open batch PRs including #195002,
-- #193028 and #198026 (title/state only, bodies
-- filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports and
-- `main`/`H1`/`H2`/`H3` types, and the
-- reduction check also inadvertently printed
-- the opening lines of its `finite_part` proof
-- (the `intro`/`interval_cases` lines, the
-- first witness and a tactic line), which were
-- seen; the witnesses above were found by
-- independent direct search and that tactic was
-- not used. No upstream proof or pull request
-- body was read, and no code was copied. This
-- is our own proof, not a claim to a new
-- upstream solution.

namespace OeisA052999H1

/-- The `n`-th prime, with `prime 1 = 2`, replicating
`OMA.S_oeis_a052999.prime` exactly. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The nonzero decimal digits of `n`, replicating
`OMA.S_oeis_a052999.nonzeroDigits` exactly. -/
def nonzeroDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).filter (fun d => d ≠ 0)

/-- `p` and `q` have the same nonzero decimal digits,
replicating `OMA.S_oeis_a052999.sameNonzeroDigits`
exactly. -/
def sameNonzeroDigits (p q : ℕ) : Prop :=
  (nonzeroDigits p).Perm (nonzeroDigits q)

private lemma prime_eq {n p : ℕ}
    (hc : Nat.count Nat.Prime p = n - 1) (hp : Nat.Prime p) :
    prime n = p := by
  have h := Nat.nth_count hp
  rwa [hc] at h

theorem h1 : ∀ n : ℕ, 4 < n → n ≤ 22 →
    ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧
      sameNonzeroDigits (prime n) q := by
  intro n hn4 hn22
  interval_cases n
  · refine ⟨101, by norm_num, ?_, ?_⟩
    · rw [show prime 5 = 11 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 5 = 11 from prime_eq (by decide) (by norm_num)]
      show ([1, 1] : List ℕ).Perm [1, 1]
      exact List.Perm.refl _
  · refine ⟨31, by norm_num, ?_, ?_⟩
    · rw [show prime 6 = 13 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 6 = 13 from prime_eq (by decide) (by norm_num)]
      show ([3, 1] : List ℕ).Perm [1, 3]
      exact List.Perm.swap 1 3 []
  · refine ⟨71, by norm_num, ?_, ?_⟩
    · rw [show prime 7 = 17 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 7 = 17 from prime_eq (by decide) (by norm_num)]
      show ([7, 1] : List ℕ).Perm [1, 7]
      exact List.Perm.swap 1 7 []
  · refine ⟨109, by norm_num, ?_, ?_⟩
    · rw [show prime 8 = 19 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 8 = 19 from prime_eq (by decide) (by norm_num)]
      show ([9, 1] : List ℕ).Perm [9, 1]
      exact List.Perm.refl _
  · refine ⟨2003, by norm_num, ?_, ?_⟩
    · rw [show prime 9 = 23 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 9 = 23 from prime_eq (by decide) (by norm_num)]
      show ([3, 2] : List ℕ).Perm [3, 2]
      exact List.Perm.refl _
  · refine ⟨200009, by norm_num, ?_, ?_⟩
    · rw [show prime 10 = 29 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 10 = 29 from prime_eq (by decide) (by norm_num)]
      show ([9, 2] : List ℕ).Perm [9, 2]
      exact List.Perm.refl _
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [show prime 11 = 31 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 11 = 31 from prime_eq (by decide) (by norm_num)]
      show ([1, 3] : List ℕ).Perm [3, 1]
      exact List.Perm.swap 3 1 []
  · refine ⟨73, by norm_num, ?_, ?_⟩
    · rw [show prime 12 = 37 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 12 = 37 from prime_eq (by decide) (by norm_num)]
      show ([7, 3] : List ℕ).Perm [3, 7]
      exact List.Perm.swap 3 7 []
  · refine ⟨401, by norm_num, ?_, ?_⟩
    · rw [show prime 13 = 41 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 13 = 41 from prime_eq (by decide) (by norm_num)]
      show ([1, 4] : List ℕ).Perm [1, 4]
      exact List.Perm.refl _
  · refine ⟨4003, by norm_num, ?_, ?_⟩
    · rw [show prime 14 = 43 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 14 = 43 from prime_eq (by decide) (by norm_num)]
      show ([3, 4] : List ℕ).Perm [3, 4]
      exact List.Perm.refl _
  · refine ⟨4007, by norm_num, ?_, ?_⟩
    · rw [show prime 15 = 47 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 15 = 47 from prime_eq (by decide) (by norm_num)]
      show ([7, 4] : List ℕ).Perm [7, 4]
      exact List.Perm.refl _
  · refine ⟨503, by norm_num, ?_, ?_⟩
    · rw [show prime 16 = 53 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 16 = 53 from prime_eq (by decide) (by norm_num)]
      show ([3, 5] : List ℕ).Perm [3, 5]
      exact List.Perm.refl _
  · refine ⟨509, by norm_num, ?_, ?_⟩
    · rw [show prime 17 = 59 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 17 = 59 from prime_eq (by decide) (by norm_num)]
      show ([9, 5] : List ℕ).Perm [9, 5]
      exact List.Perm.refl _
  · refine ⟨601, by norm_num, ?_, ?_⟩
    · rw [show prime 18 = 61 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 18 = 61 from prime_eq (by decide) (by norm_num)]
      show ([1, 6] : List ℕ).Perm [1, 6]
      exact List.Perm.refl _
  · refine ⟨607, by norm_num, ?_, ?_⟩
    · rw [show prime 19 = 67 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 19 = 67 from prime_eq (by decide) (by norm_num)]
      show ([7, 6] : List ℕ).Perm [7, 6]
      exact List.Perm.refl _
  · refine ⟨17, by norm_num, ?_, ?_⟩
    · rw [show prime 20 = 71 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 20 = 71 from prime_eq (by decide) (by norm_num)]
      show ([1, 7] : List ℕ).Perm [7, 1]
      exact List.Perm.swap 7 1 []
  · refine ⟨37, by norm_num, ?_, ?_⟩
    · rw [show prime 21 = 73 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 21 = 73 from prime_eq (by decide) (by norm_num)]
      show ([3, 7] : List ℕ).Perm [7, 3]
      exact List.Perm.swap 7 3 []
  · refine ⟨97, by norm_num, ?_, ?_⟩
    · rw [show prime 22 = 79 from prime_eq (by decide) (by norm_num)]
      norm_num
    · rw [show prime 22 = 79 from prime_eq (by decide) (by norm_num)]
      show ([9, 7] : List ℕ).Perm [7, 9]
      exact List.Perm.swap 7 9 []

end OeisA052999H1

theorem OMA.solution : OMA.R_oeis_a052999_R1.H1 :=
  OeisA052999H1.h1
