import OMAReductions.R_oeis_a319012_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Intervals

-- Step oeis-a319012.R1.H1: hypothesis H1 of
-- reduction oeis-a319012.R1
-- Credit: @Allknowingroger
--
-- -- # Left to Solve step oeis-a319012.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a319012.R1`: for `1 ≤ n ≤ 16`,
-- -- `a n` is a perfect square if and only if
-- -- `n = 2` or `n = 3`, where
-- -- `a n = ∑ i ∈ Finset.Icc 1 n,
-- -- Nat.nth Nat.Prime (n * (i - 1) + i - 1)`.
-- -- The other hypothesis of the reduction
-- -- (`H2`, no squares for `16 < n`) is not
-- -- proved here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a319012.R1.H1
-- -- Source sequence: https://oeis.org/A319012
-- -- Exact formal statement verified 2026-12-09
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing: `H1` is
-- -- `∀ n : ℕ, 1 ≤ n → n ≤ 16 →
-- -- (IsSquare (OMA.S_oeis_a319012.a n) ↔
-- -- n = 2 ∨ n = 3)` with `a` as above
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: the 96 distinct prime indices needed
-- -- are identified by a boolean prime count
-- -- (trial division by the primes up to `37`,
-- -- sound below `41 ^ 2`) checked by kernel
-- -- `decide`, giving `a 1, …, a 16 =
-- -- 2, 9, 36, 99, 224, 407, 724, 1129, 1700,
-- -- 2451, 3382, 4543, 5986, 7661, 9724,
-- -- 12041`; `9 = 3 ^ 2` and `36 = 6 ^ 2`, and
-- -- every other value lies strictly between
-- -- consecutive squares.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a319012.R1.H1.lean` is present
-- -- on upstream `lefttosolve2/open-math-agents`
-- -- main (existence/metadata only, 13449 chars,
-- -- `sorry` count 0), and upstream PR #212873
-- -- `oeis-a319012.R1.H1` by
-- -- @PhantasticUniverse is closed/merged
-- -- (title/state/author only, body filtered
-- -- out). Disclosure: the statement/reduction
-- -- checks printed only definition lines,
-- -- namespaces, imports and `main`/`H1`/`H2`
-- -- types, with reduction proof lines filtered
-- -- out before printing; a code search returned
-- -- only file names/paths. No upstream proof,
-- -- pull request or reduction body was read,
-- -- and no code was copied. This is our own
-- -- proof, not a claim to a new upstream
-- -- solution.

namespace OeisA319012H1

set_option maxRecDepth 1000000

/-- The sequence: `a n` is the sum over
`i = 1, …, n` of the prime with 0-indexed
index `n * (i - 1) + i - 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n,
    Nat.nth Nat.Prime (n * (i - 1) + i - 1)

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

/-- Boolean trial-division primality test by the
primes up to `37`; sound below `41 ^ 2`. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primeBGo [2, 3, 5, 7, 11, 13, 17, 19,
    23, 29, 31, 37] m

private theorem primeB_of_prime {m : ℕ} (hm : m.Prime) :
    primeB m = true := by
  rw [primeB, Bool.and_eq_true]
  refine ⟨by simp [hm.two_le], primeBGo_true fun d hd => ?_⟩
  by_cases hlt : m < d * d
  · exact Or.inl hlt
  · refine Or.inr (fun hmod => ?_)
    have hd2 : 2 ≤ d := by
      have h : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19,
          23, 29, 31, 37] : List ℕ), 2 ≤ d := by decide
      exact h d hd
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases hm.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · subst hself
      have hlt2 : d < d * d := by
        calc d = d * 1 := (mul_one d).symm
        _ < d * d := (Nat.mul_lt_mul_left (by omega : 0 < d)).mpr hd2
      exact hlt hlt2

private theorem prime_of_primeB {m : ℕ} (hm : m < 41 * 41)
    (h : primeB m = true) : m.Prime := by
  rw [primeB, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hsorted : ([2, 3, 5, 7, 11, 13, 17, 19,
      23, 29, 31, 37] : List ℕ).Pairwise (· ≤ ·) := by
    decide
  have hall := forall_of_primeBGo_true hsorted hgo
  have hcomplete : ∀ p ∈ List.range 41, primeB p = true →
      p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] :
        List ℕ) := by decide
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have key : ∀ e : ℕ, 2 ≤ e → e * e ≤ m → e ∣ m → False := by
    intro e he2 hee hedvd
    obtain ⟨q, hqprime, hqe⟩ :=
      Nat.exists_prime_and_dvd (by omega : e ≠ 1)
    have hqe_le : q ≤ e := Nat.le_of_dvd (by omega) hqe
    have hqq : q * q ≤ m :=
      le_trans (Nat.mul_le_mul hqe_le hqe_le) hee
    have hq41 : q < 41 := by
      by_contra hge
      rw [not_lt] at hge
      have : 41 * 41 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    have hqmem := hcomplete q (List.mem_range.mpr hq41)
      (primeB_of_prime hqprime)
    rcases hall q hqmem with hgt | hmod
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

private theorem primeB_iff {m : ℕ} (hm : m < 41 * 41) :
    primeB m = true ↔ m.Prime :=
  ⟨prime_of_primeB hm, primeB_of_prime⟩

private theorem count_eq_countP :
    ∀ m : ℕ, m ≤ 1620 →
      Nat.count Nat.Prime m = (List.range m).countP primeB
  | 0, _ => rfl
  | m + 1, hm => by
    rw [Nat.count_succ, count_eq_countP m (by omega),
      List.range_succ, List.countP_append]
    by_cases hp : Nat.Prime m
    · rw [if_pos hp]
      simp [primeB_of_prime hp]
    · rw [if_neg hp]
      have hpb : primeB m = false := by
        by_contra h
        exact hp ((primeB_iff (by omega)).mp
          (Bool.eq_true_of_not_eq_false h))
      simp [hpb]

/-- Identify the `k`-th prime (0-indexed) from a
boolean prime count below it. -/
private theorem nth_eq {k p : ℕ} (hp : p.Prime)
    (hp_le : p ≤ 1619)
    (hc : (List.range p).countP primeB = k) :
    Nat.nth Nat.Prime k = p := by
  have h := Nat.nth_count hp
  rw [count_eq_countP p (by omega), hc] at h
  exact h

private theorem nth_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_12 : Nat.nth Nat.Prime 12 = 41 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_13 : Nat.nth Nat.Prime 13 = 43 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_14 : Nat.nth Nat.Prime 14 = 47 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_15 : Nat.nth Nat.Prime 15 = 53 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_17 : Nat.nth Nat.Prime 17 = 61 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_18 : Nat.nth Nat.Prime 18 = 67 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_20 : Nat.nth Nat.Prime 20 = 73 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_21 : Nat.nth Nat.Prime 21 = 79 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_24 : Nat.nth Nat.Prime 24 = 97 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_26 : Nat.nth Nat.Prime 26 = 103 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_27 : Nat.nth Nat.Prime 27 = 107 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_28 : Nat.nth Nat.Prime 28 = 109 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_30 : Nat.nth Nat.Prime 30 = 127 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_32 : Nat.nth Nat.Prime 32 = 137 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_33 : Nat.nth Nat.Prime 33 = 139 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_34 : Nat.nth Nat.Prime 34 = 149 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_35 : Nat.nth Nat.Prime 35 = 151 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_36 : Nat.nth Nat.Prime 36 = 157 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_39 : Nat.nth Nat.Prime 39 = 173 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_40 : Nat.nth Nat.Prime 40 = 179 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_42 : Nat.nth Nat.Prime 42 = 191 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_44 : Nat.nth Nat.Prime 44 = 197 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_45 : Nat.nth Nat.Prime 45 = 199 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_48 : Nat.nth Nat.Prime 48 = 227 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_50 : Nat.nth Nat.Prime 50 = 233 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_51 : Nat.nth Nat.Prime 51 = 239 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_52 : Nat.nth Nat.Prime 52 = 241 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_54 : Nat.nth Nat.Prime 54 = 257 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_55 : Nat.nth Nat.Prime 55 = 263 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_56 : Nat.nth Nat.Prime 56 = 269 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_60 : Nat.nth Nat.Prime 60 = 283 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_63 : Nat.nth Nat.Prime 63 = 311 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_64 : Nat.nth Nat.Prime 64 = 313 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_65 : Nat.nth Nat.Prime 65 = 317 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_66 : Nat.nth Nat.Prime 66 = 331 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_68 : Nat.nth Nat.Prime 68 = 347 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_70 : Nat.nth Nat.Prime 70 = 353 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_72 : Nat.nth Nat.Prime 72 = 367 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_75 : Nat.nth Nat.Prime 75 = 383 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_77 : Nat.nth Nat.Prime 77 = 397 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_78 : Nat.nth Nat.Prime 78 = 401 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_80 : Nat.nth Nat.Prime 80 = 419 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_84 : Nat.nth Nat.Prime 84 = 439 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_85 : Nat.nth Nat.Prime 85 = 443 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_88 : Nat.nth Nat.Prime 88 = 461 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_90 : Nat.nth Nat.Prime 90 = 467 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_91 : Nat.nth Nat.Prime 91 = 479 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_96 : Nat.nth Nat.Prime 96 = 509 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_98 : Nat.nth Nat.Prime 98 = 523 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_99 : Nat.nth Nat.Prime 99 = 541 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_102 : Nat.nth Nat.Prime 102 = 563 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_104 : Nat.nth Nat.Prime 104 = 571 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_105 : Nat.nth Nat.Prime 105 = 577 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_108 : Nat.nth Nat.Prime 108 = 599 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_112 : Nat.nth Nat.Prime 112 = 617 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_117 : Nat.nth Nat.Prime 117 = 647 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_119 : Nat.nth Nat.Prime 119 = 659 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_120 : Nat.nth Nat.Prime 120 = 661 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_126 : Nat.nth Nat.Prime 126 = 709 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_128 : Nat.nth Nat.Prime 128 = 727 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_130 : Nat.nth Nat.Prime 130 = 739 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_135 : Nat.nth Nat.Prime 135 = 769 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_136 : Nat.nth Nat.Prime 136 = 773 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_140 : Nat.nth Nat.Prime 140 = 811 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_143 : Nat.nth Nat.Prime 143 = 827 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_144 : Nat.nth Nat.Prime 144 = 829 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_150 : Nat.nth Nat.Prime 150 = 877 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_153 : Nat.nth Nat.Prime 153 = 887 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_154 : Nat.nth Nat.Prime 154 = 907 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_160 : Nat.nth Nat.Prime 160 = 947 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_165 : Nat.nth Nat.Prime 165 = 983 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_168 : Nat.nth Nat.Prime 168 = 1009 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_170 : Nat.nth Nat.Prime 170 = 1019 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_176 : Nat.nth Nat.Prime 176 = 1051 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_180 : Nat.nth Nat.Prime 180 = 1087 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_187 : Nat.nth Nat.Prime 187 = 1123 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_192 : Nat.nth Nat.Prime 192 = 1171 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_195 : Nat.nth Nat.Prime 195 = 1193 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_204 : Nat.nth Nat.Prime 204 = 1259 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_208 : Nat.nth Nat.Prime 208 = 1289 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_221 : Nat.nth Nat.Prime 221 = 1399 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_224 : Nat.nth Nat.Prime 224 = 1427 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_238 : Nat.nth Nat.Prime 238 = 1499 :=
  nth_eq (by norm_num) (by norm_num) (by decide)
private theorem nth_255 : Nat.nth Nat.Prime 255 = 1619 :=
  nth_eq (by norm_num) (by norm_num) (by decide)

private theorem a_1 : a 1 = 2 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0]
private theorem a_2 : a 2 = 9 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_3]
private theorem a_3 : a 3 = 36 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_4, nth_8]
private theorem a_4 : a 4 = 99 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_5, nth_10, nth_15]
private theorem a_5 : a 5 = 224 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_6, nth_12, nth_18, nth_24]
private theorem a_6 : a 6 = 407 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_7, nth_14, nth_21, nth_28, nth_35]
private theorem a_7 : a 7 = 724 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_8, nth_16, nth_24, nth_32, nth_40, nth_48]
private theorem a_8 : a 8 = 1129 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_9, nth_18, nth_27, nth_36, nth_45, nth_54, nth_63]
private theorem a_9 : a 9 = 1700 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_10, nth_20, nth_30, nth_40, nth_50, nth_60, nth_70, nth_80]
private theorem a_10 : a 10 = 2451 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_11, nth_22, nth_33, nth_44, nth_55, nth_66, nth_77, nth_88, nth_99]
private theorem a_11 : a 11 = 3382 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_12, nth_24, nth_36, nth_48, nth_60, nth_72, nth_84, nth_96, nth_108, nth_120]
private theorem a_12 : a 12 = 4543 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_13, nth_26, nth_39, nth_52, nth_65, nth_78, nth_91, nth_104, nth_117, nth_130, nth_143]
private theorem a_13 : a 13 = 5986 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_14, nth_28, nth_42, nth_56, nth_70, nth_84, nth_98, nth_112, nth_126, nth_140, nth_154, nth_168]
private theorem a_14 : a 14 = 7661 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_15, nth_30, nth_45, nth_60, nth_75, nth_90, nth_105, nth_120, nth_135, nth_150, nth_165, nth_180, nth_195]
private theorem a_15 : a 15 = 9724 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_16, nth_32, nth_48, nth_64, nth_80, nth_96, nth_112, nth_128, nth_144, nth_160, nth_176, nth_192, nth_208, nth_224]
private theorem a_16 : a 16 = 12041 := by
  unfold a
  norm_num [Finset.sum_Icc_succ_top, nth_0, nth_17, nth_34, nth_51, nth_68, nth_85, nth_102, nth_119, nth_136, nth_153, nth_170, nth_187, nth_204, nth_221, nth_238, nth_255]

private theorem not_isSquare_of_between {s r : ℕ}
    (h1 : r * r < s) (h2 : s < (r + 1) * (r + 1)) :
    ¬ IsSquare s := by
  rintro ⟨t, ht⟩
  have ht1 : t ≤ r := by
    by_contra h
    rw [not_le] at h
    have : (r + 1) * (r + 1) ≤ t * t :=
      Nat.mul_le_mul h h
    omega
  have ht2 : r + 1 ≤ t := by
    by_contra h
    rw [not_le] at h
    have : t * t ≤ r * r :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 16 →
    (IsSquare (a n) ↔ n = 2 ∨ n = 3) := by
  intro n hn1 hn16
  interval_cases n
  · rw [a_1]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 1)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_2]
    constructor
    · intro _
      left; rfl
    · intro _
      exact ⟨3, by norm_num⟩
  · rw [a_3]
    constructor
    · intro _
      right; rfl
    · intro _
      exact ⟨6, by norm_num⟩
  · rw [a_4]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 9)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_5]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 14)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_6]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 20)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_7]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 26)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_8]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 33)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_9]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 41)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_10]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 49)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_11]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 58)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_12]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 67)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_13]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 77)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_14]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 87)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_15]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 98)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega
  · rw [a_16]
    constructor
    · intro h
      exact absurd h (not_isSquare_of_between (r := 109)
        (by norm_num) (by norm_num))
    · intro h
      rcases h with h | h <;> omega

end OeisA319012H1

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 :=
  OeisA319012H1.h1
