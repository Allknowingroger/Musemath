import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# oeis-a234972.R1.H1 — subcases (explicitly non-progress)

Stated step H1: for primes `q r` with `q = 2 * r + 1`, `7 < q`,
and `q % 7 ∉ {1, 2, 4}`, there exists a prime `p < q` such that
`2 ^ p - 1` is not a square in `ZMod q`.

This file proves honestly non-progress subcases:

* the witnesses `p = 2` and `p = 3` never work under the
  hypotheses (`3` and `7` are always squares in `ZMod q`, by
  quadratic reciprocity: `q % 3 = 2`, `q % 4 = 3`, and
  `q % 7 ∈ {3, 5, 6}`);
* structural criteria: if `q` is a square in `ZMod 31`
  (resp. `ZMod 127`) then `p = 5` (resp. `p = 7`) works, again
  by quadratic reciprocity, since `31 = 2 ^ 5 - 1` and
  `127 = 2 ^ 7 - 1` are `3` mod `4` like `q`;
* the conclusion for every such `q ≤ 50000`, by kernel-checked
  Euler-criterion witnesses `p ≤ 29` over ten chunks of the
  range, with an own trial-division primality test
  (completeness proved) to recognise the primes `q` and
  `r = (q - 1) / 2` in the range.

A bounded audit found no elementary full proof: any fixed
finite set of witness primes only imposes finitely many
Legendre-symbol conditions on `q`, so the full H1 (with `p`
growing with `q`) is untouched.  Explicitly non-progress.
-/

namespace A234972

/-- Euler criterion, one direction: if `a ^ ((q - 1) / 2) ≡ -1`
modulo a prime `q > 2`, then `a` is not a square in `ZMod q`. -/
theorem not_isSquare_of_pow_mod_eq {q a : ℕ} (hq : q.Prime)
    (hq2 : 2 < q) (h : a ^ ((q - 1) / 2) % q = q - 1) :
    ¬ IsSquare ((a : ℕ) : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < q) := ⟨hq2⟩
  rintro ⟨y, hy⟩
  have hcast : ((a : ℕ) : ZMod q) ^ ((q - 1) / 2) = -1 := by
    have hmod : a ^ ((q - 1) / 2) ≡ q - 1 [MOD q] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt (by omega)]
    have h1 : ((a ^ ((q - 1) / 2) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [Nat.cast_pow] at h1
    rw [h1, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  by_cases hy0 : y = 0
  · subst hy0
    rw [mul_zero] at hy
    rw [hy, zero_pow (by omega : (q - 1) / 2 ≠ 0)] at hcast
    exact one_ne_zero (neg_eq_zero.mp hcast.symm)
  · have hodd : 2 * ((q - 1) / 2) = q - 1 := by
      have hqodd : q % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hq with h2 | hodd
        · omega
        · exact hodd
      omega
    have hsq : ((a : ℕ) : ZMod q) ^ ((q - 1) / 2) = 1 := by
      rw [hy, mul_pow, ← pow_add]
      have hee : (q - 1) / 2 + (q - 1) / 2 = q - 1 := by omega
      rw [hee]
      exact ZMod.pow_card_sub_one_eq_one hy0
    rw [hsq] at hcast
    exact ZMod.neg_one_ne_one hcast.symm

/-- Trial division: `trial p d fuel` checks no divisor of `p` in
`[d, √p]`. -/
def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if d * d > p then true else if p % d == 0 then false else trial p (d + 2) fuel

/-- Own primality test by trial division up to `√p`. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (decide (p = 2) || (decide (p % 2 = 1) && trial p 3 p))

/-- Completeness of the trial-division primality test. -/
theorem trial_true_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → trial p d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ fuel ih =>
    intro d hd
    simp only [trial]
    by_cases hdd : d * d > p
    · rw [if_pos hdd]
    · rw [if_neg hdd]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      have hmod : ¬ (p % d == 0) := by
        simp only [beq_iff_eq]
        exact fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h)
      rw [if_neg hmod]
      exact ih (d + 2) (by omega)

theorem isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
  · exact Or.inl h2
  · exact Or.inr ⟨hodd, trial_true_of_prime hp p 3 (by norm_num)⟩

/-- Basic consequences of the H1 hypotheses. -/
theorem basic {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q) :
    3 < r ∧ q % 4 = 3 ∧ q % 3 = 2 ∧ q ≠ 31 ∧ q ≠ 127 := by
  have hr3 : 3 < r := by omega
  have hrodd : r % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hr with h2 | hodd
    · omega
    · exact hodd
  have hq4 : q % 4 = 3 := by omega
  have hr3mod : r % 3 ≠ 0 := by
    intro h
    have : 3 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr h
    rcases hr.eq_one_or_self_of_dvd 3 this with h1 | h1 <;> omega
  have hq3 : q % 3 = 2 := by
    have h1 : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases h1 with h1 | h1
    · -- then `3 ∣ q`, contradicting primality of `q > 3`
      have hdvd : 3 ∣ q := by
        rw [Nat.dvd_iff_mod_eq_zero]; omega
      rcases hq.eq_one_or_self_of_dvd 3 hdvd with h2 | h2 <;> omega
    · omega
  refine ⟨hr3, hq4, hq3, ?_, ?_⟩ <;> intro hqeq
  · -- `q = 31` gives `r = 15`, not prime
    have : r = 15 := by omega
    subst this; norm_num at hr
  · -- `q = 127` gives `r = 63`, not prime
    have : r = 63 := by omega
    subst this; norm_num at hr

/-- The witness `p = 2` never works: `2 ^ 2 - 1 = 3` is always a
square in `ZMod q` under the H1 hypotheses. -/
theorem three_isSquare {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q) :
    IsSquare ((2 ^ 2 - 1 : ℕ) : ZMod q) := by
  obtain ⟨-, hq4, hq3, -, -⟩ := basic hq hr hqr hq7
  -- `q % 3 = 2` is a nonsquare in `ZMod 3`
  have hns : ¬ IsSquare ((q : ℕ) : ZMod 3) := by
    have h2ns : ¬ IsSquare (2 : ZMod 3) := by decide
    have hcast : ((q : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod q 3, hq3]; norm_num
    rw [hcast]; exact h2ns
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := 3) (q := q) (by norm_num) hq4 (by omega)
  have h3 : IsSquare ((3 : ℕ) : ZMod q) := by
    by_contra hcon
    exact hns (hiff.mpr hcon)
  norm_num at h3 ⊢; exact h3

/-- The witness `p = 3` never works: `2 ^ 3 - 1 = 7` is always a
square in `ZMod q` under the H1 hypotheses. -/
theorem seven_isSquare {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q)
    (h71 : q % 7 ≠ 1) (h72 : q % 7 ≠ 2) (h74 : q % 7 ≠ 4) :
    IsSquare ((2 ^ 3 - 1 : ℕ) : ZMod q) := by
  obtain ⟨-, hq4, -, -, -⟩ := basic hq hr hqr hq7
  have hns : ¬ IsSquare ((q : ℕ) : ZMod 7) := by
    have hcast : ((q : ℕ) : ZMod 7) = ((q % 7 : ℕ) : ZMod 7) :=
      (ZMod.natCast_mod q 7).symm
    rw [hcast]
    have h70 : q % 7 ≠ 0 := by
      intro h
      have hdvd : 7 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr h
      rcases hq.eq_one_or_self_of_dvd 7 hdvd with h2 | h2 <;> omega
    have hcases : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
    have h3ns : ¬ IsSquare ((3 : ℕ) : ZMod 7) := by decide
    have h5ns : ¬ IsSquare ((5 : ℕ) : ZMod 7) := by decide
    have h6ns : ¬ IsSquare ((6 : ℕ) : ZMod 7) := by decide
    rcases hcases with h | h | h <;> rw [h] <;> assumption
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := 7) (q := q) (by norm_num) hq4 (by omega)
  have h7 : IsSquare ((7 : ℕ) : ZMod q) := by
    by_contra hcon
    exact hns (hiff.mpr hcon)
  norm_num at h7 ⊢; exact h7

/-- Structural criterion: if `q` is a square in `ZMod 31`,
then `p = 5` is a witness. -/
theorem criterion_31 {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q)
    (hsq : IsSquare ((q : ℕ) : ZMod 31)) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p - 1 : ℕ) : ZMod q) := by
  obtain ⟨-, hq4, -, hq31, -⟩ := basic hq hr hqr hq7
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := 31) (q := q) (by norm_num) hq4 (fun h => hq31 h.symm)
  refine ⟨5, by norm_num, by omega, ?_⟩
  have h31 : ¬ IsSquare ((31 : ℕ) : ZMod q) := hiff.mp hsq
  norm_num at h31 ⊢; exact h31

/-- Structural criterion: if `q` is a square in `ZMod 127`,
then `p = 7` is a witness. -/
theorem criterion_127 {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q)
    (hsq : IsSquare ((q : ℕ) : ZMod 127)) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p - 1 : ℕ) : ZMod q) := by
  obtain ⟨-, hq4, -, -, hq127⟩ := basic hq hr hqr hq7
  haveI : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hiff := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := 127) (q := q) (by norm_num) hq4 (fun h => hq127 h.symm)
  refine ⟨7, by norm_num, by omega, ?_⟩
  have h127 : ¬ IsSquare ((127 : ℕ) : ZMod q) := hiff.mp hsq
  norm_num at h127 ⊢; exact h127


/-- Binary modular exponentiation with fuel: `powmod fuel a e m`
computes `a ^ e % m` provided `e < 2 ^ fuel`. -/
def powmod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then powmod fuel ((a * a) % m) (e / 2) m
      else (a * powmod fuel ((a * a) % m) (e / 2) m) % m

/-- Soundness of `powmod`. -/
theorem powmod_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → 0 < m →
    powmod fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro a e m he _; interval_cases e <;> rfl
  | succ fuel ih =>
    intro a e m he hm
    have he2 : e / 2 < 2 ^ fuel := by
      have h1 : e < 2 ^ (fuel + 1) := he
      rw [pow_succ] at h1; omega
    have hbase : ((a * a) % m) ^ (e / 2) % m = (a * a) ^ (e / 2) % m :=
      Nat.ModEq.pow (e / 2) (Nat.mod_modEq (a * a) m)
    simp only [powmod]
    by_cases he0 : e = 0
    · rw [if_pos he0, he0, pow_zero]
    · rw [if_neg he0]
      by_cases heven : e % 2 = 0
      · rw [if_pos heven, ih _ _ _ he2 hm, hbase]
        congr 1
        have hthis : e = 2 * (e / 2) := by omega
        calc (a * a) ^ (e / 2) = (a ^ 2) ^ (e / 2) := by ring_nf
          _ = a ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = a ^ e := by rw [← hthis]
      · rw [if_neg heven, ih _ _ _ he2 hm, hbase]
        have hthis : e = 2 * (e / 2) + 1 := by omega
        calc a * ((a * a) ^ (e / 2) % m) % m
            = a * (a * a) ^ (e / 2) % m :=
              Nat.ModEq.mul_left a (Nat.mod_modEq ((a * a) ^ (e / 2)) m)
          _ = a ^ e % m := by
              congr 1
              calc a * (a * a) ^ (e / 2) = a * (a ^ 2) ^ (e / 2) := by ring_nf
                _ = a ^ (2 * (e / 2) + 1) := by rw [← pow_mul, pow_succ']
                _ = a ^ e := by rw [← hthis]

/-- Witness primes tried for each `q` in the finite range
(`p = 2, 3` never work, by the lemmas above). -/
def witnesses : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29]

/-- Checker for one `q`: either `q` does not satisfy the H1
hypotheses (with `r = (q - 1) / 2`), or some witness prime
`p < q` satisfies the Euler criterion
`(2 ^ p - 1) ^ ((q - 1) / 2) % q = q - 1`. -/
def checkQ (q : ℕ) : Bool :=
  !(decide (7 < q) && decide (q % 7 ≠ 1) && decide (q % 7 ≠ 2) &&
    decide (q % 7 ≠ 4) && isPrimeBool q && isPrimeBool ((q - 1) / 2)) ||
  witnesses.any (fun p =>
    decide (p < q) && (powmod 16 (2 ^ p - 1) ((q - 1) / 2) q == q - 1))

set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `0 ≤ q < 5000`. -/
theorem check_chunk1 : (List.range' 0 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `5000 ≤ q < 10000`. -/
theorem check_chunk2 : (List.range' 5000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `10000 ≤ q < 15000`. -/
theorem check_chunk3 : (List.range' 10000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `15000 ≤ q < 20000`. -/
theorem check_chunk4 : (List.range' 15000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `20000 ≤ q < 25000`. -/
theorem check_chunk5 : (List.range' 20000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `25000 ≤ q < 30000`. -/
theorem check_chunk6 : (List.range' 25000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `30000 ≤ q < 35000`. -/
theorem check_chunk7 : (List.range' 30000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `35000 ≤ q < 40000`. -/
theorem check_chunk8 : (List.range' 35000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `40000 ≤ q < 45000`. -/
theorem check_chunk9 : (List.range' 40000 5000).all checkQ = true := by
  decide +kernel


set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 100000 in
/-- Kernel-checked range `45000 ≤ q < 50000`. -/
theorem check_chunk10 : (List.range' 45000 5000).all checkQ = true := by
  decide +kernel

/-- Finite-range subcase: H1 holds for every such `q ≤ 50000`.
Explicitly non-progress: `q > 50000` outside the structural
criteria and the full H1 are untouched. -/
theorem finite_range {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q)
    (h71 : q % 7 ≠ 1) (h72 : q % 7 ≠ 2) (h74 : q % 7 ≠ 4)
    (hq50000 : q ≤ 50000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p - 1 : ℕ) : ZMod q) := by
  have hcheck : checkQ q = true := by
    have hmem : ∀ (lo len : ℕ), lo ≤ q → q < lo + len →
        (List.range' lo len).all checkQ = true → checkQ q = true := by
      intro lo len hlo hhi hall
      exact List.all_eq_true.mp hall q
        (List.mem_range'.mpr ⟨q - lo, by omega, by omega⟩)
    have hq50 : q < 50000 := by
      rcases lt_or_eq_of_le hq50000 with h | h
      · exact h
      · subst h; norm_num at hq
    have hdiv : q / 5000 ≤ 9 := by omega
    interval_cases h : q / 5000
    · exact hmem 0 5000 (by omega) (by omega) check_chunk1
    · exact hmem 5000 5000 (by omega) (by omega) check_chunk2
    · exact hmem 10000 5000 (by omega) (by omega) check_chunk3
    · exact hmem 15000 5000 (by omega) (by omega) check_chunk4
    · exact hmem 20000 5000 (by omega) (by omega) check_chunk5
    · exact hmem 25000 5000 (by omega) (by omega) check_chunk6
    · exact hmem 30000 5000 (by omega) (by omega) check_chunk7
    · exact hmem 35000 5000 (by omega) (by omega) check_chunk8
    · exact hmem 40000 5000 (by omega) (by omega) check_chunk9
    · exact hmem 45000 5000 (by omega) (by omega) check_chunk10
  have hr_eq : (q - 1) / 2 = r := by omega
  rw [checkQ, isPrimeBool_of_prime hq, hr_eq, isPrimeBool_of_prime hr] at hcheck
  simp [hq7, h71, h72, h74] at hcheck
  obtain ⟨p, hp_mem, hp_lt, hp_euler⟩ := hcheck
  have hp_prime : p.Prime := by
    fin_cases hp_mem <;> norm_num
  have hp_euler' : (2 ^ p - 1) ^ ((q - 1) / 2) % q = q - 1 := by
    rw [← powmod_eq 16 (2 ^ p - 1) ((q - 1) / 2) q (by omega) (by omega),
      hr_eq]
    exact hp_euler
  exact ⟨p, hp_prime, hp_lt,
    not_isSquare_of_pow_mod_eq hq (by omega) hp_euler'⟩

/-- Combined subcase: H1 conclusion whenever `q ≤ 50000`, or
`q` is a square in `ZMod 31`, or `q` is a square in
`ZMod 127`.  Explicitly non-progress. -/
theorem h1_subcase {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q = 2 * r + 1) (hq7 : 7 < q)
    (h71 : q % 7 ≠ 1) (h72 : q % 7 ≠ 2) (h74 : q % 7 ≠ 4)
    (h : q ≤ 50000 ∨ IsSquare ((q : ℕ) : ZMod 31) ∨
      IsSquare ((q : ℕ) : ZMod 127)) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p - 1 : ℕ) : ZMod q) := by
  rcases h with h | h | h
  · exact finite_range hq hr hqr hq7 h71 h72 h74 h
  · exact criterion_31 hq hr hqr hq7 h
  · exact criterion_127 hq hr hqr hq7 h

#print axioms three_isSquare
#print axioms seven_isSquare
#print axioms criterion_31
#print axioms criterion_127
#print axioms check_chunk1
#print axioms finite_range
#print axioms h1_subcase

end A234972
