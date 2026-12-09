import OMAReductions.R_oeis_a240130_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a240130.R1.H1: hypothesis H1 of
-- reduction oeis-a240130.R1
-- Credit: @Allknowingroger
--

-- -- # Left to Solve step oeis-a240130.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a240130.R1`: for every prime `p ≤ 500`
-- -- there is a natural `k` such that `p ^ 2 + k ^ 2`
-- -- is prime. The other hypothesis of the
-- -- reduction (`H2`, the same statement for primes
-- -- `500 < p`) is not proved here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a240130.R1.H1
-- -- Source sequence: https://oeis.org/A240130
-- -- Exact formal statement verified 2026-12-09
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing: there is no
-- -- custom definition, and `H1` is
-- -- `∀ p : ℕ, p.Prime → p ≤ 500 → ∃ k : ℕ,
-- -- (p ^ 2 + k ^ 2).Prime`
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: a boolean witness search over `k < 29`
-- -- (the largest witness needed is `k = 28`, at
-- -- `p = 443`), with primality tested by trial
-- -- division by the primes up to `499` — sound
-- -- here since every value tested is at most
-- -- `500 ^ 2 + 28 ^ 2 = 250784 < 503 ^ 2`, so any
-- -- prime divisor witnessing compositeness is at
-- -- most `502`, hence at most `499` — checked for
-- -- all `p ≤ 500` by kernel `decide`.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a240130.R1.H1.lean` is present on
-- -- upstream `lefttosolve2/open-math-agents` main
-- -- (existence/metadata only, 3094 chars, `sorry`
-- -- count 0). Disclosure: the statement/reduction
-- -- checks printed only definition lines,
-- -- namespaces, imports and `main`/`H1`/`H2`
-- -- types, with reduction proof lines filtered
-- -- out before printing; a semantic issue search
-- -- returned unrelated issue titles only, an
-- -- exact-title pull request search found no
-- -- match, and the queue's PR #177265 turned out
-- -- to be an unrelated closed/merged batch pull
-- -- request (title/state only, body filtered
-- -- out), so duplicate status rests on the
-- -- upstream proof file. No upstream proof, pull
-- -- request or reduction body was read, and no
-- -- code was copied. This is our own proof, not a
-- -- claim to a new upstream solution.

namespace OeisA240130H1

/-- The primes up to `499`. -/
private def primes499 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499]

/-- Boolean trial-division primality test, checking
prime divisors `d ≤ 499` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primes499.all fun d => m < d * d || m % d != 0

set_option maxRecDepth 16384 in
private theorem primes499_complete :
    ∀ p ∈ List.range 503, primeB p = true → p ∈ primes499 := by
  decide

private theorem mem_primes499 {q : ℕ} (hq : q.Prime)
    (hq499 : q ≤ 502) : q ∈ primes499 := by
  by_contra hnotin
  apply hnotin
  apply primes499_complete q (List.mem_range.mpr (by omega))
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes499, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m < 503 * 503)
    (h : primeB m = true) : m.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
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
    have hq502 : q ≤ 502 := by
      by_contra hge
      have hge : 503 ≤ q := by omega
      have : 503 * 503 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes499 hqprime hq502) with hgt | hmod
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

/-- Boolean search over `k < 29` for a prime
`p ^ 2 + k ^ 2`. -/
private def witnessB (p : ℕ) : Bool :=
  (List.range 29).any fun k => primeB (p ^ 2 + k ^ 2)

private theorem witness_of_witnessB {p : ℕ} (hp : p ≤ 500)
    (h : witnessB p = true) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  simp only [witnessB, List.any_eq_true, List.mem_range] at h
  obtain ⟨k, hk_mem, hk_prime⟩ := h
  refine ⟨k, prime_of_primeB ?_ hk_prime⟩
  have h1 : p ^ 2 ≤ 500 ^ 2 := Nat.pow_le_pow_left hp 2
  have h2 : k ^ 2 ≤ 28 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

set_option maxRecDepth 65536 in
private theorem all_witness :
    ∀ p ∈ List.range 501, primeB p = true → witnessB p = true := by
  decide

theorem h1 : ∀ p : ℕ, p.Prime → p ≤ 500 →
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p hp hp500
  apply witness_of_witnessB hp500
  apply all_witness p (List.mem_range.mpr (by omega))
  -- `primeB p` holds for prime `p ≤ 500`: no listed
  -- prime divisor `d` with `d * d ≤ p` divides `p`
  -- unless `d = p`, in which case `p * p ≤ p` is false.
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases hlt : p < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hd2 : 2 ≤ d := by
      have h : ∀ d ∈ primes499, 2 ≤ d := by decide
      exact h d hd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · subst hself
      have hmul : d * 2 ≤ d * d := Nat.mul_le_mul_left d hp.two_le
      omega

end OeisA240130H1

theorem OMA.solution : OMA.R_oeis_a240130_R1.H1 :=
  OeisA240130H1.h1

