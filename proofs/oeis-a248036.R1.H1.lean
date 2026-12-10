import OMAReductions.R_oeis_a248036_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.List.Range

-- Step oeis-a248036.R1.H1: hypothesis H1 of
-- reduction oeis-a248036.R1
-- Credit: @Allknowingroger
--
-- -- # Left to Solve step oeis-a248036.R1.H1
-- --
-- -- This file proves hypothesis `H1` of reduction
-- -- `oeis-a248036.R1`: for every `n` with
-- -- `1 ≤ n ≤ 900` there is a positive `m` with
-- -- `m + n ∣ sigma 1 m ^ 2 + sigma 1 n ^ 2`,
-- -- where `sigma` is
-- -- `ArithmeticFunction.sigma`. The other
-- -- hypothesis (`H2`, the same statement for
-- -- `900 < n`) is not proved here.
-- --
-- -- Problem page:
-- -- https://lefttosolve.com/p/oeis-a248036.R1.H1
-- -- Source sequence: https://oeis.org/A248036
-- -- Exact formal statement verified 2026-12-10
-- -- from upstream statement/reduction definition
-- -- lines only, with reduction proof lines
-- -- filtered out before printing: there is no
-- -- custom definition, and `H1` is
-- -- `∀ n : ℕ, 1 ≤ n → n ≤ 900 → ∃ m : ℕ,
-- -- 0 < m ∧ m + n ∣
-- -- ArithmeticFunction.sigma 1 m ^ 2 +
-- -- ArithmeticFunction.sigma 1 n ^ 2`
-- -- (statement `sorry` count 1, only statement
-- -- `main`; reductions `sorry` count 0).
-- --
-- -- Proof: an explicit witness table (the least
-- -- witness for each `n`, found by direct search;
-- -- the largest is `m = 130253` at `n = 512`),
-- -- checked by kernel `decide` in three chunks.
-- -- `sigma 1` is evaluated by `sigmaB`, which
-- -- strips prime factors `≤ 200` (using
-- -- multiplicativity of `sigma` and the
-- -- prime-power formula), then handles the
-- -- remaining factor by a trial-division
-- -- primality test or, failing that, by direct
-- -- divisor summation up to half the remaining
-- -- factor; `sigmaB` is proved equal to
-- -- `ArithmeticFunction.sigma 1` on the range
-- -- needed.
-- --
-- -- Duplicate status:
-- -- `proofs/oeis-a248036.R1.H1.lean` is present
-- -- on upstream `lefttosolve2/open-math-agents`
-- -- main (existence/metadata only, 11966 chars,
-- -- `sorry` count 0); an exact-title pull
-- -- request search returned no match, and the
-- -- problem page credit is @pankajarm
-- -- (2026-12-05, per the re-scout queue).
-- -- Disclosure: the statement/reduction checks
-- -- printed only definition lines, namespaces,
-- -- imports and `main`/`H1`/`H2` types, plus
-- -- one reduction glue line (`by_cases`), with
-- -- reduction proof lines otherwise filtered
-- -- out; a proof-file existence check
-- -- inadvertently printed an opening fragment
-- -- (import line and the start of a private
-- -- definition signature) in raw output —
-- -- seen, not used, and no code was copied.
-- -- No upstream proof, pull request or
-- -- reduction body was read. This is our own
-- -- proof, not a claim to a new upstream
-- -- solution.

namespace OeisA248036H1


open ArithmeticFunction

set_option maxRecDepth 1000000


/-- The primes up to `367`. -/
private def primes367 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367]

/-- The primes up to `200`. -/
private def primes200 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199]

/-- Trial division by a list of primes, stopping
once `d * d` exceeds `m`. -/
private def primeBGo : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, m =>
      if m < d * d then true
      else m % d != 0 && primeBGo ds m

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

/-- Boolean trial-division primality test. -/
private def primeB (m : ℕ) : Bool :=
  2 ≤ m && primeBGo primes367 m

private theorem primes367_sorted :
    primes367.Pairwise (· ≤ ·) := by
  decide

private theorem primes367_complete :
    ∀ p ∈ List.range 368, primeB p = true → p ∈ primes367 := by
  decide

private theorem mem_primes367 {q : ℕ} (hq : q.Prime)
    (hq367 : q ≤ 367) : q ∈ primes367 := by
  apply primes367_complete q (List.mem_range.mpr (by omega))
  rw [primeB, Bool.and_eq_true]
  refine ⟨by simp [hq.two_le], ?_⟩
  -- Trial division succeeds: every listed prime
  -- either exceeds `√q` or does not divide `q`.
  have key : ∀ ds : List ℕ, (∀ d ∈ ds, 2 ≤ d) →
      primeBGo ds q = true := by
    intro ds hds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [primeBGo]
      by_cases hlt : q < d * d
      · rw [if_pos hlt]
      · rw [if_neg hlt, Bool.and_eq_true]
        have hd2 : 2 ≤ d := hds d (by simp)
        refine ⟨?_, ih (fun e he =>
          hds e (List.mem_cons_of_mem d he))⟩
        simp only [bne_iff_ne, ne_eq]
        intro hmod
        have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
        rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · subst hself
          have hd2' : 2 ≤ d := hq.two_le
          have hlt' : d < d * d := by
            calc d = d * 1 := (Nat.mul_one d).symm
            _ < d * d := (Nat.mul_lt_mul_left (by omega : 0 < d)).mpr hd2'
          omega
  apply key
  decide

private theorem prime_of_primeB {m : ℕ} (hm : m < 368 * 368)
    (h : primeB m = true) : m.Prime := by
  rw [primeB, Bool.and_eq_true] at h
  obtain ⟨hm2, hgo⟩ := h
  have hm2 : 2 ≤ m := by simpa using hm2
  have hall := forall_of_primeBGo_true primes367_sorted hgo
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
    have hq367 : q ≤ 367 := by
      by_contra hge
      have hge : 368 ≤ q := by omega
      have : 368 * 368 ≤ q * q := Nat.mul_le_mul hge hge
      omega
    rcases hall q (mem_primes367 hqprime hq367) with hgt | hmod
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

private theorem primes200_prime :
    ∀ p ∈ primes200, p.Prime := by
  have h : ∀ p ∈ primes200, primeB p = true := by decide
  intro p hp
  have hp200 : p ≤ 200 := by
    have : ∀ p ∈ primes200, p ≤ 200 := by decide
    exact this p hp
  exact prime_of_primeB (by omega) (h p hp)

/-- Sum of the divisors of `m` that are at most `k`,
accumulated downwards. -/
private def dsumGo (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
      dsumGo m d (if m % (d + 1) = 0 then acc + (d + 1) else acc)

/-- `m` plus the sum of its proper divisors that are
at most `m / 2`; this equals `sigma 1 m`. -/
private def dsumHalf (m : ℕ) : ℕ := m + dsumGo m (m / 2) 0

private theorem dsumGo_eq (m : ℕ) :
    ∀ (k acc : ℕ), dsumGo m k acc =
      acc + ∑ d ∈ Finset.Icc 1 k, (if d ∣ m then d else 0) := by
  intro k
  induction k with
  | zero => intro acc; simp [dsumGo]
  | succ k ih =>
    intro acc
    rw [dsumGo, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases h : (k + 1) ∣ m
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h]; omega
    · have hmod : m % (k + 1) ≠ 0 := by
        exact fun hmod => h (Nat.dvd_of_mod_eq_zero hmod)
      rw [if_neg hmod, if_neg h]; omega

private theorem dsumHalf_eq_sigma {m : ℕ} (hm : 0 < m) :
    dsumHalf m = sigma 1 m := by
  have hdiv : m.divisors =
      insert m ((Finset.Icc 1 (m / 2)).filter (· ∣ m)) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, -⟩
      by_cases hdm : d = m
      · exact Or.inl hdm
      · refine Or.inr ⟨⟨?_, ?_⟩, hdvd⟩
        · exact Nat.pos_of_dvd_of_pos hdvd hm
        · have hdvd' := hdvd
          obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k
            · simp at hk; omega
            · simp at hk; exact absurd hk.symm hdm
            · omega
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd' hm
          have h2d : d * 2 ≤ d * k :=
            Nat.mul_le_mul_left d hk2
          omega
    · rintro (rfl | ⟨⟨-, -⟩, hdvd⟩)
      · exact ⟨dvd_refl d, by omega⟩
      · exact ⟨hdvd, by omega⟩
  have hnotmem : m ∉ (Finset.Icc 1 (m / 2)).filter (· ∣ m) := by
    intro hmem
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    omega
  rw [dsumHalf, dsumGo_eq, sigma_one_apply, hdiv,
    Finset.sum_insert hnotmem, Finset.sum_filter]
  omega

/-- Strip all factors of `p` from `m`, with fuel.
Returns the exponent and the remaining factor. -/
private def strip : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m => (0, m)
  | fuel + 1, p, m =>
      if m % p = 0 then
        let r := strip fuel p (m / p)
        (r.1 + 1, r.2)
      else (0, m)

private theorem strip_spec :
    ∀ (fuel p m : ℕ), 2 ≤ p → 0 < m → m ≤ fuel →
      ∃ e m', strip fuel p m = (e, m') ∧ m = p ^ e * m' ∧
        0 < m' ∧ ¬ p ∣ m' ∧ m' ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro p m _ hm hle; omega
  | succ fuel ih =>
    intro p m hp hm hle
    rw [strip]
    by_cases hmod : m % p = 0
    · rw [if_pos hmod]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hpm : p ≤ m := Nat.le_of_dvd hm hdvd
      have hdivpos : 0 < m / p :=
        Nat.div_pos hpm (by omega)
      have hdivlt : m / p < m :=
        Nat.div_lt_self hm (by omega)
      obtain ⟨e, m', hstrip, hmul, hm'pos, hnotdvd, hm'le⟩ :=
        ih p (m / p) hp hdivpos (by omega)
      refine ⟨e + 1, m', by rw [hstrip], ?_, hm'pos, hnotdvd,
        le_trans hm'le (le_of_lt hdivlt)⟩
      rw [pow_succ]
      calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      _ = p * (p ^ e * m') := by rw [hmul]
      _ = p ^ e * p * m' := by ring
    · rw [if_neg hmod]
      refine ⟨0, m, rfl, by simp, hm, ?_, le_refl m⟩
      exact fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- `1 + p + ... + p ^ e`. -/
private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e + p ^ (e + 1)

private theorem geom_eq_sum (p e : ℕ) :
    geom p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih]
    conv_rhs => rw [Finset.sum_range_succ]

/-- Evaluate `sigma 1 m` by stripping the listed
prime factors, then handling the remainder. -/
private def sigmaBGo : List ℕ → ℕ → ℕ → ℕ
  | [], m, acc =>
      acc * (if primeB m then m + 1 else dsumHalf m)
  | p :: ps, m, acc =>
      let r := strip m p m
      sigmaBGo ps r.2 (acc * geom p r.1)

private theorem sigmaBGo_eq :
    ∀ (ps : List ℕ) (m acc : ℕ),
      (∀ p ∈ ps, p.Prime) → 0 < m → m < 368 * 368 →
      sigmaBGo ps m acc = acc * sigma 1 m := by
  intro ps
  induction ps with
  | nil =>
    intro m acc _ hm hbound
    rw [sigmaBGo]
    by_cases hprime : primeB m = true
    · rw [if_pos hprime]
      have hpm : m.Prime := prime_of_primeB hbound hprime
      have hsigma : sigma 1 m = m + 1 := by
        conv_lhs => rw [show m = m ^ 1 from (pow_one m).symm]
        rw [sigma_one_apply_prime_pow hpm]
        simp [Finset.sum_range_succ, Nat.add_comm]
      rw [hsigma]
    · have hprime' : primeB m = false := by
        cases h : primeB m with
        | false => rfl
        | true => exact absurd h hprime
      rw [if_neg (by simp [hprime']), dsumHalf_eq_sigma hm]
  | cons p ps ih =>
    intro m acc hps hm hbound
    have hp : p.Prime := hps p (by simp)
    obtain ⟨e, m', hstrip, hmul, hm'pos, hnotdvd, hm'le⟩ :=
      strip_spec m p m hp.two_le hm (le_refl m)
    rw [sigmaBGo, hstrip]
    simp only []
    rw [ih m' (acc * geom p e)
      (fun q hq => hps q (List.mem_cons_of_mem p hq))
      hm'pos (lt_of_le_of_lt hm'le hbound)]
    have hcop : Nat.Coprime (p ^ e) m' :=
      Nat.Coprime.pow_left e
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnotdvd)
    have hsigma : sigma 1 m = geom p e * sigma 1 m' := by
      conv_lhs => rw [hmul]
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_apply_prime_pow hp, ← geom_eq_sum]
    rw [hsigma]; ring

/-- Boolean-evaluable `sigma 1`. -/
private def sigmaB (m : ℕ) : ℕ := sigmaBGo primes200 m 1

private theorem sigmaB_eq {m : ℕ} (hm : 0 < m)
    (hbound : m < 368 * 368) : sigmaB m = sigma 1 m := by
  rw [sigmaB, sigmaBGo_eq primes200 m 1 primes200_prime hm hbound,
    one_mul]

/-- Least witness `m` for each `n = 1, ..., 900`,
found by direct search. -/
private def wit : List ℕ :=
  [1, 3, 2, 1, 10, 6, 3, 50,
  1, 5, 34, 28, 7, 6, 10, 18,
  3, 16, 33, 5, 20, 14, 83, 24,
  1, 10, 10, 12, 56, 6, 33, 2,
  15, 11, 93, 13, 204, 27, 52, 38,
  17, 6, 7, 6, 15, 14, 5, 944,
  1, 8, 17, 39, 32, 33, 5, 24,
  7, 59, 58, 15, 36, 66, 32426, 709,
  3, 6, 270, 33, 11, 20, 10, 45,
  201, 96, 85, 24, 27, 20, 171, 10,
  17161, 34, 23, 17, 5, 14, 22, 56,
  136, 165, 57, 56, 35, 62, 6, 6,
  148, 55, 18, 393, 145, 42, 358, 60,
  15, 17, 55, 284, 741, 130, 325, 96,
  32, 30, 21, 58, 53, 170, 201, 24,
  1, 96, 51, 61, 11, 47, 129, 2047,
  19, 6, 246, 60, 27, 11, 190, 89,
  442, 6, 351, 84, 15, 52, 75, 397,
  17, 10, 72, 97, 56, 6, 249, 88,
  17, 54, 70, 26, 13, 27, 33, 44,
  34, 875, 6, 68, 15, 14, 125, 5,
  1, 10, 79, 28, 160, 114, 330, 58,
  15, 26, 90, 24, 495, 15, 77, 38,
  47, 70, 161, 92, 104, 44, 129, 52,
  105, 40, 51, 65, 106, 42, 253, 5202,
  7, 79, 89, 37, 83, 639, 83, 772,
  47, 30, 30, 68, 187, 43, 35, 24,
  55, 56, 71, 14, 143, 66, 33, 46,
  8, 476, 85, 118, 124, 42, 65, 119,
  11, 60, 21, 55, 340, 239, 136, 51,
  57, 1755, 167, 6, 5, 42, 178, 152,
  69, 22, 533, 28, 35, 190, 33, 9,
  187, 30, 46, 12, 207, 52, 65, 56,
  16, 54, 133, 12, 55, 67, 238, 187,
  23, 665, 115, 60, 69, 130, 77, 86,
  72, 24, 2505, 40, 159, 150, 33, 2,
  1, 34, 52, 436, 47, 6, 11, 476,
  147, 27, 21, 92, 163, 166, 182, 688,
  180, 34, 148, 84, 31, 158, 35, 88,
  60, 26, 69, 76, 221, 42, 29, 70,
  18, 62, 253, 2293, 111, 204, 1048, 5,
  295, 30, 85, 60, 4055, 71, 115, 52,
  73, 735, 17, 76, 202, 66, 57, 56,
  71, 23, 145, 44, 351, 118, 5, 155,
  915, 158, 341, 166, 123, 86, 266, 540,
  1, 130, 914, 28, 85, 154, 582, 170,
  99, 74, 34, 412, 207, 322, 33, 24,
  32, 234, 205, 12, 259, 62, 33, 116,
  31, 210, 77, 169, 261, 102, 164, 55,
  71, 416, 472, 123, 144, 506, 22, 45,
  51, 14, 189, 150, 623, 269, 1702, 168,
  475, 22, 69, 372, 149, 166, 20, 26,
  623, 94, 39, 28, 84, 191, 10, 44,
  115, 136, 94, 49, 153, 17, 117, 248,
  528, 88, 74, 292, 27, 30, 1161, 214,
  4, 26, 485, 166, 517, 44, 168, 612,
  369, 72, 155, 160, 4, 27, 65, 120,
  6009, 10, 90, 44, 32, 6, 129, 136,
  15, 410, 550, 212, 787, 42, 505, 140,
  60, 102, 409, 34, 288, 170, 187, 132,
  204, 114, 102, 1641, 299, 6, 345, 140,
  184, 10, 105, 96, 247, 143, 122, 82,
  115, 78, 1087, 44, 91, 380, 145, 216,
  87, 70, 41, 276, 53, 30, 129, 130253,
  319, 386, 205, 44, 445, 565, 297, 24,
  395, 378, 1239, 88, 115, 130, 205, 56,
  1, 66, 135, 252, 82, 42, 689, 184,
  231, 312, 736, 89, 2064, 40, 245, 44,
  777, 30, 24910, 130, 1573, 60, 123, 96,
  177, 138, 23, 40, 22, 154, 21, 137,
  15, 356, 17, 60, 27, 68, 12017, 119,
  931, 318, 846, 40, 19, 66, 513, 4501,
  16, 1343, 77, 76, 219, 138, 345, 485,
  116, 26, 246, 24, 259, 22, 318, 814,
  136, 222, 107, 104, 115, 39, 42, 24,
  171, 94, 470, 96, 5, 28, 1905, 204,
  116, 185, 369, 68, 13567, 166, 217, 62,
  1366, 62, 78, 46, 91, 70, 27, 244,
  2872, 250, 141, 52, 5, 138, 201, 88,
  455, 146, 265, 204, 13, 658, 133, 428,
  44, 78, 36, 140, 105, 20, 173, 153,
  119, 682, 1397, 132, 92, 168, 65, 74,
  9340, 62, 74, 60, 687, 382, 105, 56,
  135, 855, 133, 55, 605, 230, 213, 138,
  2865, 23, 413, 131, 1111, 42, 249, 445,
  255, 83, 235, 316, 179, 114, 661, 73,
  17, 142, 21, 582, 459, 170, 1755, 24,
  143, 1066, 33, 28, 298, 66, 297, 321,
  7, 314, 253, 76, 64, 154, 859, 348,
  375, 246, 167, 26, 408, 1808, 465, 74,
  879, 45649, 497, 21, 295, 6, 75, 420,
  72448, 170, 85, 308, 2296, 418, 5, 44,
  865, 306, 685, 44, 107, 230, 736, 56,
  71, 1967, 147, 133, 99, 66, 561, 184,
  161, 290, 415, 28, 15, 410, 393, 440,
  178, 390, 87, 132, 288, 56, 108, 65,
  5523, 62, 561, 208, 391, 69, 34, 474,
  199, 247, 94, 86, 371, 382, 133, 17285,
  192, 142, 241, 265, 195, 119, 489, 408,
  21775, 49, 165, 828, 415, 177, 33, 253,
  216, 674, 494, 28, 27, 154, 118, 2812,
  107, 763, 736, 84, 2077, 140, 30, 480,
  495, 280, 847, 160, 1894, 138, 747, 376,
  215, 298, 1055, 158, 157, 142, 197, 148,
  704, 390, 38, 89, 47, 44, 145, 120,
  1, 1378, 390, 1116, 1008, 69, 273, 17,
  431, 136, 753, 255, 2917, 426, 145, 344,
  2523, 306, 711, 56, 115, 110, 161, 90,
  7, 879, 1105, 220, 155, 102, 249, 298,
  9172, 54, 162, 284, 39, 736, 141, 112,
  442, 288, 2250, 96, 339, 14, 18, 152,
  391, 190, 177, 972, 355, 124, 152, 29,
  127, 27, 253, 61]

/-- Boolean check of the witness for `n`. -/
private def check (n : ℕ) : Bool :=
  let m := wit.getD (n - 1) 0
  0 < m && (sigmaB m ^ 2 + sigmaB n ^ 2) % (m + n) == 0

set_option maxHeartbeats 8000000 in
private theorem check_chunk1 :
    ∀ n ∈ List.range 301, 1 ≤ n → check n = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem check_chunk2 :
    ∀ n ∈ List.range 601, 301 ≤ n → check n = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem check_chunk3 :
    ∀ n ∈ List.range 901, 601 ≤ n → check n = true := by
  decide +kernel

private theorem check_all {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 900) :
    check n = true := by
  by_cases h1 : n ≤ 300
  · exact check_chunk1 n (List.mem_range.mpr (by omega)) hn1
  by_cases h2 : n ≤ 600
  · exact check_chunk2 n (List.mem_range.mpr (by omega)) (by omega)
  · exact check_chunk3 n (List.mem_range.mpr (by omega)) (by omega)

theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 900 →
    ∃ m : ℕ, 0 < m ∧
      m + n ∣ sigma 1 m ^ 2 + sigma 1 n ^ 2 := by
  intro n hn1 hn2
  have hcheck := check_all hn1 hn2
  rw [check] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨hmpos, hmod⟩ := hcheck
  have hmpos : 0 < wit.getD (n - 1) 0 := by simpa using hmpos
  have hmbound : wit.getD (n - 1) 0 < 368 * 368 := by
    have h : ∀ n ∈ List.range 901, 1 ≤ n →
        wit.getD (n - 1) 0 < 368 * 368 := by decide +kernel
    exact h n (List.mem_range.mpr (by omega)) hn1
  refine ⟨wit.getD (n - 1) 0, hmpos, ?_⟩
  rw [← sigmaB_eq hmpos hmbound,
    ← sigmaB_eq (by omega : 0 < n) (by omega)]
  exact Nat.dvd_of_mod_eq_zero hmod

end OeisA248036H1

theorem OMA.solution : OMA.R_oeis_a248036_R1.H1 :=
  OeisA248036H1.h1
