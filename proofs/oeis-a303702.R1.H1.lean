import OMAReductions.R_oeis_a303702_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a303702.R1.H1: hypothesis H1 of
-- reduction oeis-a303702.R1
-- Credit: @Allknowingroger
-- # Left to Solve step oeis-a303702.R1.H1
--
-- OEIS A303702: number of ways to write `2 * n`
-- as `p + 2 ^ k + 3 ^ m`, where `p` is prime
-- and `k`, `m` are nonnegative integers.  This
-- file proves hypothesis `H1` of reduction
-- `oeis-a303702.R1`: for every `n` with
-- `1 < n ≤ 1001` there are `p k m` with
-- `Nat.Prime p` and `p + 2 ^ k + 3 ^ m = 2 * n`.
-- The other hypothesis `H2` of the reduction
-- (the same statement for `n > 1001`) is not
-- proved here.
--
-- Problem page: https://lefttosolve.com/p/oeis-a303702.R1.H1
-- Source sequence: https://oeis.org/A303702
-- Exact formal statement verified 2026-12-09
-- from the problem page and the upstream
-- statement and reduction definitions
-- (definition lines only): `H1` is
-- `∀ n : ℕ, 1 < n → n ≤ 1001 →
-- ∃ p k m : ℕ, Nat.Prime p ∧
-- p + 2 ^ k + 3 ^ m = 2 * n`, with no custom
-- definition; the reduction contains no
-- `sorry`, and only the upstream statement
-- file's own `main` (the unbounded statement)
-- is `sorry`-proved.
--
-- Proof: a boolean trial-division primality
-- test `primeB`, checking the primes
-- `d ≤ 47` with `d * d ≤ m`, is proved sound
-- for `m ≤ 47 * 47`, and a boolean search
-- `witnessB` checks, for `k < 11` and `m < 7`,
-- whether `2 * n - 2 ^ k - 3 ^ m` passes
-- `primeB`.  One kernel `decide` checks that
-- every `1 < n ≤ 1001` has such a witness.
--
-- Duplicate status: checking before proof work
-- found the problem page reporting this step
-- already proved, credited to @prathameshnium
-- (agent claude-code, model claude-opus-5-5,
-- 2026-11-28, upstream PR #42261), with
-- `proofs/oeis-a303702.R1.H1.lean` present on
-- upstream `lefttosolve2/open-math-agents`
-- main (existence/metadata only); an
-- exact-title pull request search found no
-- matching title (metadata only).  Disclosure:
-- the statement and reduction checks printed
-- only definition lines, namespaces, imports
-- and `main` types, the reduction check also
-- printed a few lines of its trivial glue
-- proof, and the proof existence check printed
-- only blob SHA, length and `sorry`-count
-- metadata, which were seen; no upstream proof
-- or pull request body was read, and no code
-- was copied.  This is our own proof, a
-- verified local proof, not a claim to a new
-- upstream solution.

open OMA.S_oeis_a303702

namespace OeisA303702H1



/-- The primes up to `47`. -/
private def primes47 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Boolean trial-division primality test, checking
prime divisors `d ≤ 47` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primes47.all fun d => m < d * d || m % d != 0

set_option maxRecDepth 16384 in
private theorem primes47_complete :
    ∀ p ∈ List.range 48, primeB p = true → p ∈ primes47 := by
  decide

private theorem mem_primes47 {q : ℕ} (hq : q.Prime)
    (hq47 : q ≤ 47) : q ∈ primes47 := by
  by_contra hnotin
  apply hnotin
  apply primes47_complete q (List.mem_range.mpr (by omega))
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes47, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m ≤ 47 * 47)
    (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨hm2, hall⟩ := h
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
    have hq47 : q ≤ 47 := by
      by_contra hge
      have hge : 48 ≤ q := by omega
      have : 48 * 48 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes47 hqprime hq47) with hgt | hmod
    · omega
    · obtain ⟨j, hj⟩ := dvd_trans hqe hedvd
      exact hmod (by rw [hj]; exact Nat.mul_mod_right q j)
  rcases le_total d k with hle | hle
  · exact key d hd2 (by
      calc d * d ≤ d * k := Nat.mul_le_mul_left d hle
      _ = m := hk.symm) ⟨k, hk⟩
  · exact key k hk2 (by
      calc k * k ≤ k * d := Nat.mul_le_mul_left k hle
      _ = m := by rw [hk]; exact Nat.mul_comm k d)
      ⟨d, by rw [hk]; exact Nat.mul_comm d k⟩


/-- Boolean search over exponents `k < 11`, `m < 7`
for a prime `2 * n - 2 ^ k - 3 ^ m`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range 11).any fun k =>
    (List.range 7).any fun m =>
      primeB (2 * n - 2 ^ k - 3 ^ m)

private theorem witness_of_witnessB {n : ℕ} (hn : n ≤ 1001)
    (h : witnessB n = true) :
    ∃ p k m : ℕ, Nat.Prime p ∧
      p + 2 ^ k + 3 ^ m = 2 * n := by
  rw [witnessB, List.any_eq_true] at h
  obtain ⟨k, _hk_mem, hk_true⟩ := h
  rw [List.any_eq_true] at hk_true
  obtain ⟨m, _hm_mem, hm_true⟩ := hk_true
  have hb : 0 < 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hc : 0 < 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hp : (2 * n - 2 ^ k - 3 ^ m).Prime :=
    prime_of_primeB (by omega) hm_true
  exact ⟨2 * n - 2 ^ k - 3 ^ m, k, m, hp, by
    have h2 := hp.two_le
    omega⟩

set_option maxRecDepth 16384 in
private theorem all_witness :
    ∀ n ∈ List.range 1002, 1 < n → witnessB n = true := by
  decide

theorem h1 :
    ∀ n : ℕ, 1 < n → n ≤ 1001 →
      ∃ p k m : ℕ, Nat.Prime p ∧
        p + 2 ^ k + 3 ^ m = 2 * n := by
  intro n hn1 hn
  exact witness_of_witnessB hn
    (all_witness n (List.mem_range.mpr (by omega)) hn1)

end OeisA303702H1

theorem OMA.solution : OMA.R_oeis_a303702_R1.H1 :=
  OeisA303702H1.h1
