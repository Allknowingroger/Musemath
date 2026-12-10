import OMAReductions.R_oeis_a373634_R1
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases

-- Step oeis-a373634.R1.H1: hypothesis H1 of
-- reduction oeis-a373634.R1
-- Credit: @Allknowingroger
--
--
-- # Left to Solve step oeis-a373634.R1.H1
--
-- This file proves hypothesis `H1` of reduction
-- `oeis-a373634.R1`: `9314` is positive and is
-- not representable as a practical number plus a
-- 17-gonal number `k * (15 * k - 13) / 2`. The
-- maximality tail `H2` (every non-representable
-- positive integer is at most `9314`) is not
-- proved here.
--
-- Problem page:
-- https://lefttosolve.com/p/oeis-a373634.R1.H1
-- Source sequence: https://oeis.org/A373634
-- Exact formal statement verified 2026-12-10
-- from upstream statement/reduction definition
-- lines only: `IsPractical`, `polygonal` and
-- `IsRepresentable` as below, `H1` the
-- membership above and `H2` the maximality tail
-- (statement `sorry` count 1, only statement
-- `main`; reductions `sorry` count 0).
--
-- Proof: the polygonal summand forces `k ≤ 35`,
-- leaving 36 candidate practical summands `p`.
-- For each, a small `m ≤ p` (at most `121`) has
-- the sum of the divisors of `p` not exceeding
-- `m` strictly below `m`, checked by kernel
-- `decide`; but a subset of divisors summing to
-- `m` would consist of such divisors, so `p` is
-- not practical.
--
-- Duplicate status:
-- `proofs/oeis-a373634.R1.H1.lean` is present
-- on upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only, 2357 chars,
-- `sorry` count 0), and exact-title pull
-- request #156504 by @drdedge is closed and
-- merged (title/state/author only, body
-- filtered out). Disclosure: the
-- statement/reduction checks printed definition
-- lines, namespaces, imports and
-- `main`/`H1`/`H2` types only, with proof lines
-- suppressed; a proof-file existence check
-- inadvertently printed its import line and the
-- opening words of its doc comment, seen and
-- not used. No upstream proof, pull request or
-- reduction proof body was read, and no code
-- was copied. This is our own proof, not a
-- claim to a new upstream solution.

namespace OeisA373634H1

open OMA.S_oeis_a373634

theorem not_practical {p m : ℕ} (hm : m ≤ p)
    (h : ∑ d ∈ (Finset.range (m + 1)).filter (· ∣ p), d < m) :
    ¬ IsPractical p := by
  rintro ⟨hp, hall⟩
  obtain ⟨s, hs, hsum⟩ := hall m hm
  have hsub : s ⊆ (Finset.range (m + 1)).filter (· ∣ p) := by
    intro d hd
    have hddiv : d ∣ p := (Nat.mem_divisors.mp (hs hd)).1
    have hdle : d ≤ m := by
      have hle := Finset.single_le_sum (f := fun i : ℕ => i)
        (fun i _ => Nat.zero_le i) hd
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hddiv⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.zero_le i)
  omega

theorem h1 : 9314 ∈ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hprac, hsum⟩
  have hp0 : 0 < p := hprac.1
  have hk : k ≤ 35 := by
    by_contra hgt
    have hk36 : 36 ≤ k := by omega
    have h1 : 36 * 527 ≤ k * (15 * k - 13) :=
      Nat.mul_le_mul hk36 (by omega)
    have h2 : 9486 ≤ polygonal k := by
      have hdiv : 36 * 527 / 2 ≤ k * (15 * k - 13) / 2 :=
        Nat.div_le_div_right h1
      unfold polygonal
      omega
    omega
  interval_cases k
  · have hp : p = 9314 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9313 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9297 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9266 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9220 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 43) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9159 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 9083 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8992 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 64) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8886 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 13) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8765 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8629 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8478 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 121) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8312 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 16) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 8131 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 7935 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 7724 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 8) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 7498 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 7257 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 7001 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 6730 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 6444 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 92) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 6143 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 5827 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 5496 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 61) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 5150 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 4789 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 4413 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 4022 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 4) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 3616 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 64) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 3195 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 2759 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 2308 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 8) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 1842 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 13) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 1361 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 865 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 2) (by norm_num) (by decide +kernel) hprac
  · have hp : p = 354 := by
      norm_num [polygonal] at hsum
      omega
    subst hp
    exact not_practical (m := 13) (by norm_num) (by decide +kernel) hprac

end OeisA373634H1

theorem OMA.solution : OMA.R_oeis_a373634_R1.H1 :=
  OeisA373634H1.h1
