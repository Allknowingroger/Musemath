import Mathlib.Tactic

/-!
# oeis-a249902.R1.H2 — subcases
# (explicitly non-progress)

Stated step H2: for every natural `k` with
`1000 < k`, `k % 30 = 12`, `k + 1` prime,
`2 * 3^k - 1` prime and `2 * 3^k + 1` prime,
`(3^(k+1) - 1) / 2` is not prime.

Genuine attempt (bounded, honest): fresh scout
batch a returned `steps_paused` on two
consecutive deals, so dealing stopped for this
iteration and no leases were taken or released
and no working lease or notes were held. The
chosen problem comes from stored scout
metadata (cancelled iteration 213 batch a
deal 0, othersWorking 0, points 22), ID
matched character-for-character. Outside
Lean, every `k = 30*t + 12` with
`33 <= t <= 333` (so `k <= 10002`) was
checked: in all but six cases a prime factor
at most `200000` of `2 * 3^k - 1` or
`2 * 3^k + 1`, or a factor of `k + 1`,
already contradicts a hypothesis; in the
six remaining cases (`k = 2112, 2502, 3252,
4662, 4812, 9132`) Miller-Rabin tests found
both `2 * 3^k - 1` and `2 * 3^k + 1`
composite, so no `k <= 10002` satisfies all
the hypotheses. No covering congruence or
other general argument was found, and the
full H2 is untouched.

Honestly non-progress subcases:
* conclusion for `1000 < k <= 2012` with
  `k % 30 = 12`: the 34 values
  `k = 30*t + 12`, `33 <= t <= 66`, in two
  chunks of 17 by `interval_cases`; each case
  exhibits a prime factor `q <= 147779` of
  `2 * 3^k - 1` or `2 * 3^k + 1` (primality
  of `q` by `norm_num`, divisibility by
  kernel `decide` on the exact numerals,
  with `maxRecDepth` and
  `exponentiation.threshold` raised and
  disclosed; no `native_decide`), contradicting
  a hypothesis;
* a factor-obstruction criterion;
* necessary condition: if `(3^(k+1)-1)/2` is
  prime then every divisor of `k + 1` is `1`
  or `k + 1` itself.
Explicitly non-progress. No
`sorry`/`native_decide` (words in comment
only).
-/

namespace OeisA249902H2

theorem not_prime_of_dvd_lt {q n : ℕ}
    (hq : q.Prime) (hdvd : q ∣ n) (hlt : q < n) :
    ¬ n.Prime := by
  intro hp
  have hq2 := hq.two_le
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · omega

theorem factor_obstruction {k q : ℕ}
    (hq : q.Prime)
    (hdvd : q ∣ 2 * 3^k - 1 ∨ q ∣ 2 * 3^k + 1)
    (hlt : q < 2 * 3^k - 1) :
    ¬ ((2 * 3^k - 1).Prime ∧
      (2 * 3^k + 1).Prime) := by
  rintro ⟨hm, hp⟩
  rcases hdvd with h | h
  · exact not_prime_of_dvd_lt hq h hlt hm
  · exact not_prime_of_dvd_lt hq h (by omega) hp

theorem bound_of_le {k q : ℕ} (hk : 12 ≤ k)
    (hq : q ≤ 147779) : q < 2 * 3^k - 1 := by
  have h : (3:ℕ)^12 ≤ 3^k :=
    Nat.pow_le_pow_right (by norm_num) hk
  norm_num at h ⊢
  omega

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
theorem chunk1 {t : ℕ} (hlo : 33 ≤ t)
    (hhi : t ≤ 49)
    (hm : (2 * 3^(30*t+12) - 1).Prime)
    (hp : (2 * 3^(30*t+12) + 1).Prime) :
    ¬ ((3^(30*t+12+1) - 1)/2).Prime := by
  interval_cases t
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1002) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 6007) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1032) (q := 6007)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 83) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1062) (q := 83)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 601) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1092) (q := 601)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1122) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 223) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1152) (q := 223)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 1753) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1182) (q := 1753)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 43) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1212) (q := 43)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1242) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 131) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1272) (q := 131)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 23) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1302) (q := 23)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 113) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1332) (q := 113)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1362) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 89) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1392) (q := 89)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 43) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1422) (q := 43)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 431) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1452) (q := 431)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1482) (q := 17)
              (by norm_num) (by norm_num)
            omega))

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
theorem chunk2 {t : ℕ} (hlo : 50 ≤ t)
    (hhi : t ≤ 66)
    (hm : (2 * 3^(30*t+12) - 1).Prime)
    (hp : (2 * 3^(30*t+12) + 1).Prime) :
    ¬ ((3^(30*t+12+1) - 1)/2).Prime := by
  interval_cases t
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 107) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1512) (q := 107)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 263) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1542) (q := 263)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 23977) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1572) (q := 23977)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1602) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 23) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1632) (q := 23)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 47) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1662) (q := 47)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 127) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1692) (q := 127)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1722) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 78347) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1752) (q := 78347)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 5569) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1782) (q := 5569)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 4759) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1812) (q := 4759)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1842) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 257) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1872) (q := 257)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 977) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1902) (q := 977)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 147779) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1932) (q := 147779)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hp
      (not_prime_of_dvd_lt (q := 17) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1962) (q := 17)
              (by norm_num) (by norm_num)
            omega))
  · exact absurd hm
      (not_prime_of_dvd_lt (q := 383) (by norm_num)
        (by decide)
        (by have := bound_of_le (k := 1992) (q := 383)
              (by norm_num) (by norm_num)
            omega))

theorem finite_range {k : ℕ} (hlo : 1000 < k)
    (hhi : k ≤ 2012) (hmod : k % 30 = 12)
    (hk1 : (k + 1).Prime)
    (hm : (2 * 3^k - 1).Prime)
    (hp : (2 * 3^k + 1).Prime) :
    ¬ ((3^(k+1) - 1)/2).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 30 * t + 12 :=
    ⟨k / 30, by omega⟩
  by_cases ht : t ≤ 49
  · exact chunk1 (by omega) ht hm hp
  · exact chunk2 (by omega) (by omega) hm hp

theorem h2_subcase {k : ℕ} (hlo : 1000 < k)
    (hhi : k ≤ 2012) (hmod : k % 30 = 12)
    (hk1 : (k + 1).Prime)
    (hm : (2 * 3^k - 1).Prime)
    (hp : (2 * 3^k + 1).Prime) :
    ¬ ((3^(k+1) - 1)/2).Prime :=
  finite_range hlo hhi hmod hk1 hm hp

theorem half_dvd {d m : ℕ} (h : d ∣ m) :
    (3^d - 1)/2 ∣ (3^m - 1)/2 := by
  obtain ⟨c, hc⟩ :=
    Nat.pow_sub_one_dvd_pow_sub_one 3 h
  refine ⟨c, ?_⟩
  have hA : 3^d - 1 = 2 * ((3^d - 1)/2) := by
    rw [Nat.two_mul_div_two_of_even]
    exact Nat.Odd.sub_odd (Odd.pow (by norm_num))
      (by norm_num)
  have hB : 3^m - 1 = 2 * ((3^m - 1)/2) := by
    rw [Nat.two_mul_div_two_of_even]
    exact Nat.Odd.sub_odd (Odd.pow (by norm_num))
      (by norm_num)
  have h2 : 2 * ((3^m - 1)/2) =
      2 * (((3^d - 1)/2) * c) := by
    calc 2 * ((3^m - 1)/2) = 3^m - 1 := hB.symm
      _ = (3^d - 1) * c := hc
      _ = 2 * (((3^d - 1)/2) * c) := by
        nth_rewrite 1 [hA]; ring
  exact Nat.mul_left_cancel (by norm_num) h2

theorem necessary_of_prime {k d : ℕ}
    (hp : ((3^(k+1) - 1)/2).Prime)
    (hd : d ∣ k + 1) : d = 1 ∨ d = k + 1 := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  right
  by_cases hdk : d = k + 1
  · exact hdk
  exfalso
  have hdvd := half_dvd hd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · have hd2 : 2 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0] at hd; simp at hd
      · omega
    have hpow : (3:ℕ)^2 ≤ 3^d :=
      Nat.pow_le_pow_right (by norm_num) hd2
    norm_num at hpow
    omega
  · have hdlt : d < k + 1 := by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hpow : (3:ℕ)^d < 3^(k+1) :=
      Nat.pow_lt_pow_right (by norm_num) hdlt
    have hA : 3^d - 1 = 2 * ((3^d - 1)/2) := by
      rw [Nat.two_mul_div_two_of_even]
      exact Nat.Odd.sub_odd (Odd.pow (by norm_num))
        (by norm_num)
    have hB : 3^(k+1) - 1 =
        2 * ((3^(k+1) - 1)/2) := by
      rw [Nat.two_mul_div_two_of_even]
      exact Nat.Odd.sub_odd (Odd.pow (by norm_num))
        (by norm_num)
    have h2 := congrArg (fun x => 2 * x) h
    rw [← hA, ← hB] at h2
    have hpos : 1 ≤ 3^d :=
      Nat.one_le_pow d 3 (by norm_num)
    omega

#print axioms chunk1
#print axioms chunk2
#print axioms finite_range
#print axioms h2_subcase
#print axioms factor_obstruction
#print axioms bound_of_le
#print axioms half_dvd
#print axioms necessary_of_prime

end OeisA249902H2
