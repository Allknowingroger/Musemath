import OMAReductions.R_oeis_a187757_R1
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Basic

-- Step oeis-a187757.R1.H1: hypothesis H1 of
-- reduction oeis-a187757.R1
-- Credit: @Allknowingroger
--
-- -- # Left to Solve step oeis-a187757.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a187757.R1`: for every `n` with
-- -- `1 < n ≤ 1001` there are positive `x y` with
-- -- `x + y = n` and `6 * x - 1`, `6 * x + 1`,
-- -- `6 * y + 1` and `6 * y + 5` all prime. The
-- -- other hypothesis of the reduction (`H2`, the
-- -- same statement for `1001 < n`) is not proved
-- -- here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a187757.R1.H1
-- -- Source sequence: https://oeis.org/A187757
-- -- Exact formal statement verified 2026-12-10
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing: there is no
-- -- custom definition, and `H1` is
-- -- `∀ n : ℕ, 1 < n → n ≤ 1001 → ∃ x y : ℕ,
-- -- 0 < x ∧ 0 < y ∧ x + y = n ∧
-- -- (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧
-- -- (6 * y + 1).Prime ∧ (6 * y + 5).Prime`
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: a boolean witness search over
-- -- `x < n` (the largest first witness needed
-- -- is `x = 385`), with primality tested by
-- -- trial division by the primes up to `79`,
-- -- stopping once `d * d` exceeds the candidate
-- -- — sound here since every value tested is at
-- -- most `6 * 1000 + 5 = 6005 < 80 ^ 2`, so any
-- -- prime divisor witnessing compositeness is
-- -- at most `79` — checked for all
-- -- `1 < n ≤ 1001` by kernel `decide`.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a187757.R1.H1.lean` is present
-- -- on upstream `lefttosolve2/open-math-agents`
-- -- main (existence/metadata only, 6628 chars,
-- -- `sorry` count 0), and upstream PR #40419
-- -- `oeis-a187757.R1.H1` by @prathameshnium is
-- -- closed/merged (title/state/author only,
-- -- body filtered out). Disclosure: the
-- -- statement/reduction checks printed only
-- -- definition lines, namespaces, imports and
-- -- `main`/`H1`/`H2` types (including the
-- -- reduction's doc-comment line for `H2`),
-- -- with reduction proof lines filtered out
-- -- before printing, and a semantic issue
-- -- search returned unrelated issue titles
-- -- only. No upstream proof, pull request or
-- -- reduction body was read, and no code was
-- -- copied. This is our own proof, not a claim
-- -- to a new upstream solution.

namespace OeisA187757H1

set_option maxRecDepth 1000000

/-- The primes up to `79`. -/
private def primes79 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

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
prime divisors `d ≤ 79` with `d * d ≤ m`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primeBGo primes79 m

private theorem primes79_sorted :
    primes79.Pairwise (· ≤ ·) := by
  decide

private theorem primes79_complete :
    ∀ p ∈ List.range 80, primeB p = true → p ∈ primes79 := by
  decide

private theorem mem_primes79 {q : ℕ} (hq : q.Prime)
    (hq79 : q ≤ 79) : q ∈ primes79 := by
  by_contra hnotin
  apply hnotin
  apply primes79_complete q (List.mem_range.mpr (by omega))
  rw [primeB, Bool.and_eq_true]
  refine ⟨by simp [hq.two_le], primeBGo_true fun d hd => ?_⟩
  have hd2 : 2 ≤ d := by
    have h : ∀ d ∈ primes79, 2 ≤ d := by decide
    exact h d hd
  by_cases hlt : q < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · exact hnotin (hself ▸ hd)

private theorem prime_of_primeB {m : ℕ} (hm : m < 80 * 80)
    (h : primeB m = true) : m.Prime := by
  rw [primeB, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hall := forall_of_primeBGo_true primes79_sorted hgo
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
    have hq79 : q ≤ 79 := by
      by_contra hge
      have hge : 80 ≤ q := by omega
      have : 80 * 80 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes79 hqprime hq79) with hgt | hmod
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

/-- Boolean search for a witness `x` for `n`. -/
private def witnessB (n : ℕ) : Bool :=
  (List.range n).any fun x =>
    0 < x && primeB (6 * x - 1) && primeB (6 * x + 1) &&
    primeB (6 * (n - x) + 1) && primeB (6 * (n - x) + 5)

private theorem witness_of_witnessB {n : ℕ}
    (hn : n ≤ 1001) (h : witnessB n = true) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧
      (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  simp only [witnessB, List.any_eq_true, List.mem_range] at h
  obtain ⟨x, hx_mem, hx⟩ := h
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨hx0, h1⟩, h2⟩, h3⟩, h4⟩ := hx
  have hx0 : 0 < x := by simpa using hx0
  refine ⟨x, n - x, hx0, by omega, by omega,
    prime_of_primeB (by omega) h1,
    prime_of_primeB (by omega) h2,
    prime_of_primeB (by omega) h3,
    prime_of_primeB (by omega) h4⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
private theorem all_witness :
    ∀ n ∈ List.range 1002, 1 < n → witnessB n = true := by
  decide

theorem h1 : ∀ n : ℕ, 1 < n → n ≤ 1001 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧
      (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  intro n hn1 hn2
  exact witness_of_witnessB hn2
    (all_witness n (List.mem_range.mpr (by omega)) hn1)

end OeisA187757H1

theorem OMA.solution : OMA.R_oeis_a187757_R1.H1 :=
  OeisA187757H1.h1
