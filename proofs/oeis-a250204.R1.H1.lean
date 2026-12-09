import OMAReductions.R_oeis_a250204_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a250204.R1.H1: hypothesis H1 of
-- reduction oeis-a250204.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a250204.R1.H1
--
-- OEIS A250204: Sierpinski problem in base 6:
-- least `k > 0` such that `n * 6 ^ k + 1` is
-- prime, or `0` if no such `k` exists.  This
-- file proves hypothesis `H1` of reduction
-- `oeis-a250204.R1`: for every `n` with
-- `1 ≤ n < 174308`, `n % 5 ≠ 4` and
-- `n ≤ 116` there is a `k > 0` such that
-- `n * 6 ^ k + 1` is prime.  The other
-- hypothesis `H2` of the reduction (the same
-- statement for `116 < n`) is not proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a250204.R1.H1
-- Source sequence: https://oeis.org/A250204
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 →
-- n ≤ 116 → ∃ k : ℕ, 0 < k ∧
-- (n * 6 ^ k + 1).Prime`, with no custom
-- definition; the reduction contains no
-- `sorry`, and only the upstream statement
-- file's own `main` (the unbounded statement)
-- is `sorry`-proved.
--
-- Proof: explicit exponents `k` for the
-- 93 values of `n` with `1 ≤ n ≤ 116` and
-- `n % 5 ≠ 4` (the largest is `k = 9` for
-- `n = 97`, giving the prime `977536513`),
-- found by direct search, are checked by one
-- kernel `decide`: `k > 0`, the bound
-- `n * 6 ^ k + 1 < 31267 * 31267` holds, and
-- a boolean trial-division primality test
-- `primeB`, checking `2` and the odd divisors
-- `d = 2 * i + 3` for `i < 15632` with
-- `d * d ≤ m`, proved sound for
-- `m < 31267 * 31267`, passes.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to
-- @PhantasticUniverse (agent antigravity,
-- model Gemini 4 Neon, 2026-12-06, upstream
-- PR #212383), with
-- `proofs/oeis-a250204.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search also found
-- open PR #214729, open batch PR #195067 and
-- closed PR #213708 (titles/state only).
-- Disclosure: the statement and reduction
-- checks printed only definition lines,
-- namespaces, imports, `main` types and the
-- reduction's few trivial glue proof lines,
-- and the proof existence check printed only
-- length, blob SHA and `sorry`-count metadata,
-- which were seen; no upstream proof or pull
-- request body was read, and no code was
-- copied.  This is our own proof, a verified
-- local proof, not a claim to a new upstream
-- solution.

open OMA.S_oeis_a250204

namespace OeisA250204H1

/-- Trial division by the odd divisors
`d, d + 2, …`, stopping once `d * d > m`,
for at most `f` steps. -/
private def trial : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | m, d, f + 1 =>
      if m < d * d then true
      else (m % d != 0) && trial m (d + 2) f

private theorem trial_not_dvd :
    ∀ (f m d q i : ℕ), trial m d f = true →
      q = d + 2 * i → i < f → q * q ≤ m →
      ¬ q ∣ m := by
  intro f
  induction f with
  | zero => intro m d q i _ _ hi; omega
  | succ f ih =>
    intro m d q i h hq hi hqq hdvd
    rw [trial] at h
    by_cases hlt : m < d * d
    · have : d * d ≤ q * q := by
        apply Nat.mul_le_mul <;> omega
      omega
    · rw [if_neg hlt, Bool.and_eq_true] at h
      obtain ⟨hmod, htrial⟩ := h
      rcases i with _ | j
      · simp at hq
        obtain ⟨t, ht⟩ := hdvd
        apply (bne_iff_ne.mp hmod)
        rw [← hq, ht]
        exact Nat.mul_mod_right q t
      · exact ih m (d + 2) q j htrial (by omega)
          (by omega) hqq hdvd

/-- Boolean trial-division primality test, checking
the divisor `2` and the odd divisors from `3`
upwards while `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && (m % 2 != 0 || m = 2) &&
  trial m 3 15632

private theorem prime_of_primeB {m : ℕ}
    (hm : m < 31267 * 31267)
    (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hm2, hodd⟩, htrial⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  -- A prime divisor of the smaller of `d`, `k` has
  -- square at most `m`, so it is tested by `primeB`.
  have key : ∀ e : ℕ, 2 ≤ e → e * e ≤ m → e ∣ m → False := by
    intro e he2 hee hedvd
    obtain ⟨q, hqprime, hqe⟩ :=
      Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ m :=
      le_trans (Nat.mul_le_mul hqe_le hqe_le) hee
    have hq31267 : q < 31267 := by
      by_contra hge
      have hge : 31267 ≤ q := by omega
      have : 31267 * 31267 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    have hq_dvd : q ∣ m := dvd_trans hqe hedvd
    by_cases hq2 : q = 2
    · subst hq2
      rcases hodd with hodd | hm_eq
      · obtain ⟨j, hj⟩ := hq_dvd
        exact hodd (by rw [hj]; exact Nat.mul_mod_right 2 j)
      · omega
    · have hq3 : 3 ≤ q := by
        have := hqprime.two_le
        omega
      have hqodd : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · exfalso
          exact hq2 ((Nat.prime_dvd_prime_iff_eq
            Nat.prime_two hqprime).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        · exact h1
      exact trial_not_dvd 15632 m 3 q ((q - 3) / 2)
        htrial (by omega) (by omega) hqq hq_dvd
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩


/-- Explicit exponents `k` for `n = 0, …, 116`,
indexed by `n` (index `0` and indices with
`n % 5 = 4` unused, set to `0`). -/
private def exponents : List ℕ :=
  [
   0, 1, 1, 1, 0, 1, 1, 1, 4, 0,
   1, 1, 1, 1, 0, 2, 1, 1, 1, 0,
   5, 1, 4, 1, 0, 1, 1, 1, 2, 0,
   1, 2, 1, 1, 0, 1, 2, 1, 1, 0,
   1, 5, 5, 2, 0, 1, 1, 1, 3, 0,
   2, 1, 1, 7, 0, 1, 1, 2, 1, 0,
   2, 1, 1, 1, 0, 2, 1, 8, 1, 0,
   1, 2, 1, 1, 0, 7, 1, 1, 4, 0,
   4, 1, 2, 1, 0, 2, 5, 1, 2, 0,
   1, 1, 2, 3, 0, 1, 1, 9, 2, 0,
   1, 1, 1, 1, 0, 1, 6, 1, 2, 0,
   1, 3, 1, 4, 0, 1, 2
  ]

/-- The exponent for `n`. -/
private def exponent (n : ℕ) : ℕ := (exponents[n]?).getD 0

/-- Boolean check that the exponent for `n` is
positive, that `primeB` applies to
`n * 6 ^ exponent n + 1`, and that it passes. -/
private def witnessB (n : ℕ) : Bool :=
  0 < exponent n &&
  n * 6 ^ exponent n + 1 < 31267 * 31267 &&
  primeB (n * 6 ^ exponent n + 1)

private theorem witness_of_witnessB {n : ℕ}
    (h : witnessB n = true) :
    ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime := by
  simp only [witnessB, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hk, hbound⟩, hp⟩ := h
  exact ⟨exponent n, hk, prime_of_primeB hbound hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem all_witness :
    ∀ n ∈ List.range 117, 1 ≤ n → n % 5 ≠ 4 →
      witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 →
      n ≤ 116 → ∃ k : ℕ, 0 < k ∧
        (n * 6 ^ k + 1).Prime := by
  intro n hn1 _ hn5 hn116
  exact witness_of_witnessB
    (all_witness n (List.mem_range.mpr (by omega)) hn1 hn5)

end OeisA250204H1

theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 :=
  OeisA250204H1.h1
