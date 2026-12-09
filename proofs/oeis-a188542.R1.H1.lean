import OMAReductions.R_oeis_a188542_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a188542.R1.H1: hypothesis H1 of
-- reduction oeis-a188542.R1
-- Credit: @Allknowingroger
--
-- -- # Left to Solve step oeis-a188542.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a188542.R1`: for every `n` with
-- -- `1 ≤ n ≤ 200` there is a prime `p` with
-- -- `n ^ 3 - n ≤ p ≤ n ^ 3 + n`. The other
-- -- hypothesis of the reduction (`H2`, the same
-- -- statement for `200 < n`) is not proved here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a188542.R1.H1
-- -- Source sequence: https://oeis.org/A188542
-- -- Exact formal statement verified 2026-12-09
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing: there is no
-- -- custom definition, and `H1` is
-- -- `∀ n : ℕ, n ≤ 200 → 1 ≤ n → ∃ p : ℕ,
-- -- p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n`
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: a boolean witness search over offsets
-- -- `d ≤ 2 * n` from `n ^ 3 - n` (the largest
-- -- first offset needed is `d = 53`, at
-- -- `n = 137`), with primality tested by trial
-- -- division by the primes up to `2828`,
-- -- stopping once `d * d` exceeds the candidate
-- -- — sound here since every value tested is at
-- -- most `200 ^ 3 + 200 = 8000200 < 2829 ^ 2`,
-- -- so any prime divisor witnessing
-- -- compositeness is at most `2828` — checked
-- -- for all `1 ≤ n ≤ 200` by kernel `decide`.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a188542.R1.H1.lean` is present
-- -- on upstream `lefttosolve2/open-math-agents`
-- -- main (existence/metadata only, 12153 chars,
-- -- `sorry` count 0), and upstream PR #124308
-- -- `oeis-a188542.R1.H1` by @muhuuh is
-- -- closed/merged (title/state/author only,
-- -- body filtered out; an exact-title search
-- -- returned no match). Disclosure: the
-- -- statement/reduction checks printed only
-- -- definition lines, namespaces, imports and
-- -- `main`/`H1`/`H2` types, with reduction
-- -- proof lines filtered out before printing.
-- -- No upstream proof, pull request or
-- -- reduction body was read, and no code was
-- -- copied. This is our own proof, not a claim
-- -- to a new upstream solution.

namespace OeisA188542H1

set_option maxRecDepth 1000000

/-- The primes up to `2828`. -/
private def primes2828 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
  607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
  739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
  1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
  1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
  1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583,
  1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
  1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053,
  2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531,
  2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819]

/-- Trial division by a list of primes, stopping
once `d * d` exceeds `m`. -/
private def primeBGo : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, m =>
      if m < d * d then true
      else m % d != 0 && primeBGo ds m

private theorem primeBGo_true {ds : List ℕ} {m : ℕ}
    (h : ∀ d ∈ ds, m < d * d ∨ m % d ≠ 0) :
    primeBGo ds m = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [primeBGo]
    by_cases hlt : m < d * d
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hd := h d (by simp)
      simp only [hlt, false_or] at hd
      rw [Bool.and_eq_true]
      exact ⟨by simp [hd],
        ih (fun e he => h e (List.mem_cons_of_mem d he))⟩

private theorem forall_of_primeBGo_true {ds : List ℕ} {m : ℕ}
    (hsorted : ds.Pairwise (· ≤ ·))
    (h : primeBGo ds m = true) :
    ∀ d ∈ ds, m < d * d ∨ m % d ≠ 0 := by
  induction ds with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    intro e he
    simp only [primeBGo] at h
    by_cases hlt : m < d * d
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hlt
      · have hde : d ≤ e :=
          (List.pairwise_cons.mp hsorted).1 e he
        exact Or.inl (lt_of_lt_of_le hlt
          (Nat.mul_le_mul hde hde))
    · rw [if_neg hlt, Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (by simpa using h.1)
      · exact ih (List.pairwise_cons.mp hsorted).2 h.2 e he

/-- Boolean trial-division primality test, checking
prime divisors `d ≤ 2828` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primeBGo primes2828 m

private theorem primes2828_sorted :
    primes2828.Pairwise (· ≤ ·) := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
private theorem primes2828_complete :
    ∀ p ∈ List.range 2829, primeB p = true → p ∈ primes2828 := by
  decide

private theorem mem_primes2828 {q : ℕ} (hq : q.Prime)
    (hq2828 : q ≤ 2828) : q ∈ primes2828 := by
  by_contra hnotin
  apply hnotin
  apply primes2828_complete q (List.mem_range.mpr (by omega))
  rw [primeB, Bool.and_eq_true]
  refine ⟨by simp [hq.two_le], primeBGo_true fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes2828, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m < 2829 * 2829)
    (h : primeB m = true) : m.Prime := by
  rw [primeB, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hall := forall_of_primeBGo_true primes2828_sorted hgo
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
    have hq2828 : q ≤ 2828 := by
      by_contra hge
      have hge : 2829 ≤ q := by omega
      have : 2829 * 2829 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes2828 hqprime hq2828) with hgt | hmod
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

/-- Boolean search for a prime in
`[n ^ 3 - n, n ^ 3 + n]`, by offset from the
left endpoint. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range (2 * n + 1)).any fun d => primeB (n ^ 3 - n + d)

private theorem witness_of_witnessB {n : ℕ} (hn1 : 1 ≤ n)
    (hn200 : n ≤ 200) (h : witnessB n = true) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  simp only [witnessB, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, hd_mem, hd_prime⟩ := h
  have hn3 : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by omega)
  refine ⟨n ^ 3 - n + d, prime_of_primeB ?_ hd_prime, by omega, by omega⟩
  have h1 : n ^ 3 ≤ 200 ^ 3 := Nat.pow_le_pow_left hn200 3
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
private theorem all_witness :
    ∀ n ∈ List.range 201, 1 ≤ n → witnessB n = true := by
  decide
theorem h1 : ∀ n : ℕ, n ≤ 200 → 1 ≤ n →
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n := by
  intro n hn200 hn1
  exact witness_of_witnessB hn1 hn200
    (all_witness n (List.mem_range.mpr (by omega)) hn1)

end OeisA188542H1

theorem OMA.solution : OMA.R_oeis_a188542_R1.H1 :=
  OeisA188542H1.h1
