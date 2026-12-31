import Mathlib.Tactic

/-!
# oeis-a361914.R1.H1 subcases
# (explicitly non-progress)

Stated step: for all naturals `p b c l`,
if `p` is prime, `2 <= b`, `2 <= c`,
`l` is prime, `5 <= l`,
`p = 1 + b + b ^ 2` and
`p = ∑ i ∈ Finset.range l, c ^ i`,
then `p = 31 ∨ p = 8191`.
The two solutions are `31 = 1 + 5 + 25`
`= 1 + 2 + 4 + 8 + 16` and
`8191 = 1 + 90 + 8100 = 2 ^ 13 - 1`.

Genuine attempt (bounded, honest): desk
batch a (cap 8) dealt five steps, then
returned `steps_paused` on two consecutive
deals, so dealing stopped. This candidate
(deal a2, othersWorking 0, points 14) was
kept on its dealt lease; the other four
leases were released verified, and the
working lease is released after the proof.
ID matched character-for-character.
Outside Lean, every `b <= 10 ^ 6` with
`1 + b + b ^ 2` prime (88117 values) was
checked for a repunit representation
`∑ i ∈ Finset.range l, c ^ i` with `l`
prime at least 5, and every repunit with
`c <= 200000` and prime length at least 5
(`l <= 13` for large `c`) was checked for
the form `1 + b + b ^ 2`; only
`(p, b, c, l) = (31, 5, 2, 5)` and
`(8191, 90, 2, 13)` occur. But this is a
Nagell-Ljunggren-type exponential
Diophantine equation (repunit values that
are also of the form `1 + b + b ^ 2`),
not available in Mathlib. Full step
untouched.

Result: conclusion for `b < 202`, four
chunks of 50 by `interval_cases`:
composite `1 + b + b ^ 2` refuted by a
factor certificate, prime values refuted
via the necessary conditions `c ^ 4 <= p`,
`2 ^ (l - 1) <= p` and `l ∣ p - 1`
(order of `c` modulo `p`), leaving only
finitely many `(c, l)` pairs checked by
`norm_num`; plus a factor criterion,
necessary conditions, and infinite
congruence families `b % 7 ∈ {2, 4}`,
`b % 13 ∈ {3, 9}`, `b % 19 ∈ {7, 11}`
(where `7`, `13`, `19` respectively
divide `1 + b + b ^ 2`). Explicitly
non-progress.
-/

namespace OeisA361914

/-- Factor criterion: a nontrivial divisor
of `1 + b + b ^ 2` refutes primality. -/
theorem criterion {p b q : ℕ}
    (hp : p.Prime) (hpb : p = 1 + b + b ^ 2)
    (hq : q ∣ 1 + b + b ^ 2)
    (hq1 : q ≠ 1) (hq2 : q ≠ 1 + b + b ^ 2) :
    False := by
  have hqp : q ∣ p := hpb ▸ hq
  rcases hp.eq_one_or_self_of_dvd q hqp with h | h
  · exact hq1 h
  · exact hq2 (h.trans hpb)

/-- Necessary conditions: bounds on `c`
and `l`, `c < p`, `31 <= p`, and
`l ∣ p - 1` (the order of `c` modulo `p`
is `l`, since `c ^ l ≡ 1 [MOD p]` and
`c ≢ 1 [MOD p]`). -/
theorem necessary {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i) :
    c ^ 4 ≤ p ∧ 2 ^ (l - 1) ≤ p ∧ c < p ∧
      31 ≤ p ∧ l ∣ p - 1 := by
  have hterm : c ^ (l - 1) ≤
      ∑ i ∈ Finset.range l, c ^ i :=
    Finset.single_le_sum
      (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [← hsum] at hterm
  have hc4 : c ^ 4 ≤ p :=
    le_trans
      (pow_le_pow_right₀ (by omega) (by omega))
      hterm
  have h2l : 2 ^ (l - 1) ≤ p :=
    le_trans
      (pow_le_pow_left₀ (by norm_num) hc _)
      hterm
  have hcp : c < p := by
    have h : c ^ 1 < c ^ 4 :=
      pow_lt_pow_right₀ hc (by norm_num)
    simp only [pow_one] at h
    omega
  have hp31 : 31 ≤ p := by
    have hsub : ∑ i ∈ Finset.range 5, c ^ i ≤
        ∑ i ∈ Finset.range l, c ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega))
        (fun i _ _ => Nat.zero_le _)
    rw [← hsum] at hsub
    have h1 : (2 : ℕ) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hc 2
    have h2 : (2 : ℕ) ^ 3 ≤ c ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hc 3
    have h3 : (2 : ℕ) ^ 4 ≤ c ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hc 4
    have h5 : ∑ i ∈ Finset.range 5, c ^ i =
        1 + c + c ^ 2 + c ^ 3 + c ^ 4 := by
      norm_num [Finset.sum_range_succ]
    rw [h5] at hsub
    norm_num at h1 h2 h3
    omega
  refine ⟨hc4, h2l, hcp, hp31, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact l.Prime := ⟨hl⟩
  set a : ZMod p := (c : ZMod p) with ha
  have ha0 : a ≠ 0 := by
    rw [ha, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have ha1 : a ≠ 1 := by
    rw [ha]
    intro h
    have h2 : c % p = 1 := by
      have hval := congrArg ZMod.val h
      simpa [ZMod.val_natCast, ZMod.val_one,
        hp.one_lt] using hval
    rw [Nat.mod_eq_of_lt hcp] at h2
    omega
  have hpow : a ^ l = 1 := by
    have hgeom := geom_sum_mul a l
    have hsumz : (∑ i ∈ Finset.range l, a ^ i)
        = 0 := by
      have hcast :
          ((∑ i ∈ Finset.range l, c ^ i : ℕ) :
            ZMod p) = 0 := by
        rw [← hsum]
        exact ZMod.natCast_self p
      rw [Nat.cast_sum] at hcast
      simpa [ha] using hcast
    rw [hsumz, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr ha0
  have hul : u ^ l = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu, hpow,
      Units.val_one]
  have hu1 : u ≠ 1 := by
    intro h
    apply ha1
    rw [← hu, h, Units.val_one]
  have hord : orderOf u = l :=
    orderOf_eq_prime hul hu1
  have hdvd : orderOf u ∣
      Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord, Fintype.card_units, ZMod.card p]
    at hdvd
  exact hdvd

/-- Congruence family: if `b % 7 ∈ {2, 4}`
and `3 <= b`, then `7 ∣ 1 + b + b ^ 2`
with `1 + b + b ^ 2 ≠ 7`, so the
hypotheses are contradictory. -/
theorem family_seven {p b c l : ℕ}
    (hp : p.Prime) (hb : 3 ≤ b) (_hc : 2 ≤ c)
    (_hl : l.Prime) (_hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (_hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hmod : b % 7 = 2 ∨ b % 7 = 4) :
    p = 31 ∨ p = 8191 := by
  exfalso
  have hdvd : 7 ∣ 1 + b + b ^ 2 := by
    have hmodeq : (1 + b + b ^ 2) % 7 = 0 := by
      have h1 : (1 + b + b ^ 2) % 7 =
          (1 + b % 7 + (b % 7) ^ 2) % 7 := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [h1]
      rcases hmod with h | h <;> simp [h]
    exact Nat.dvd_of_mod_eq_zero hmodeq
  exact criterion hp hpb hdvd (by norm_num)
    (by nlinarith [hb, sq_nonneg (b - 3)])

/-- Congruence family modulo `13`. -/
theorem family_thirteen {p b c l : ℕ}
    (hp : p.Prime) (hb : 4 ≤ b) (_hc : 2 ≤ c)
    (_hl : l.Prime) (_hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (_hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hmod : b % 13 = 3 ∨ b % 13 = 9) :
    p = 31 ∨ p = 8191 := by
  exfalso
  have hdvd : 13 ∣ 1 + b + b ^ 2 := by
    have hmodeq : (1 + b + b ^ 2) % 13 = 0 := by
      have h1 : (1 + b + b ^ 2) % 13 =
          (1 + b % 13 + (b % 13) ^ 2) % 13 := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [h1]
      rcases hmod with h | h <;> simp [h]
    exact Nat.dvd_of_mod_eq_zero hmodeq
  exact criterion hp hpb hdvd (by norm_num)
    (by nlinarith [hb, sq_nonneg (b - 4)])

/-- Congruence family modulo `19`. -/
theorem family_nineteen {p b c l : ℕ}
    (hp : p.Prime) (hb : 5 ≤ b) (_hc : 2 ≤ c)
    (_hl : l.Prime) (_hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (_hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hmod : b % 19 = 7 ∨ b % 19 = 11) :
    p = 31 ∨ p = 8191 := by
  exfalso
  have hdvd : 19 ∣ 1 + b + b ^ 2 := by
    have hmodeq : (1 + b + b ^ 2) % 19 = 0 := by
      have h1 : (1 + b + b ^ 2) % 19 =
          (1 + b % 19 + (b % 19) ^ 2) % 19 := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [h1]
      rcases hmod with h | h <;> simp [h]
    exact Nat.dvd_of_mod_eq_zero hmodeq
  exact criterion hp hpb hdvd (by norm_num)
    (by nlinarith [hb, sq_nonneg (b - 5)])

theorem chunk1 {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hlo : 2 ≤ b) (hhi : b < 52) :
    p = 31 ∨ p = 8191 := by
  interval_cases b
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 1 := by
      by_contra hcon
      have hcon' : 2 ≤ c := by omega
      have hpow : (2 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 3 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 3 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 1 := by
      by_contra hcon
      have hcon' : 2 ≤ c := by omega
      have hpow : (2 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 4 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 4 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · left
    norm_num at hpb
    exact hpb
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 2 := by
      by_contra hcon
      have hcon' : 3 ≤ c := by omega
      have hpow : (3 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 6 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 6 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 2 := by
      by_contra hcon
      have hcon' : 3 ≤ c := by omega
      have hpow : (3 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 7 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 7 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 3 := by
      by_contra hcon
      have hcon' : 4 ≤ c := by omega
      have hpow : (4 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 8 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 3 := by
      by_contra hcon
      have hcon' : 4 ≤ c := by omega
      have hpow : (4 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 8 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 3 := by
      by_contra hcon
      have hcon' : 4 ≤ c := by omega
      have hpow : (4 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 8 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 4 := by
      by_contra hcon
      have hcon' : 5 ≤ c := by omega
      have hpow : (5 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 9 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 9 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 4 := by
      by_contra hcon
      have hcon' : 5 ≤ c := by omega
      have hpow : (5 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 9 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 9 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 4 := by
      by_contra hcon
      have hcon' : 5 ≤ c := by omega
      have hpow : (5 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 9 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 9 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 4 := by
      by_contra hcon
      have hcon' : 5 ≤ c := by omega
      have hpow : (5 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 10 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 10 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 5 := by
      by_contra hcon
      have hcon' : 6 ≤ c := by omega
      have hpow : (6 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 10 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 10 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 5 := by
      by_contra hcon
      have hcon' : 6 ≤ c := by omega
      have hpow : (6 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 11 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 31) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 6 := by
      by_contra hcon
      have hcon' : 7 ≤ c := by omega
      have hpow : (7 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 11 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 6 := by
      by_contra hcon
      have hcon' : 7 ≤ c := by omega
      have hpow : (7 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 11 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 37) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 7 := by
      by_contra hcon
      have hcon' : 8 ≤ c := by omega
      have hpow : (8 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 12 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 12 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim

theorem chunk2 {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hlo : 52 ≤ b) (hhi : b < 102) :
    p = 31 ∨ p = 8191 := by
  interval_cases b
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 7 := by
      by_contra hcon
      have hcon' : 8 ≤ c := by omega
      have hpow : (8 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 12 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 12 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 31) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 7 := by
      by_contra hcon
      have hcon' : 8 ≤ c := by omega
      have hpow : (8 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 12 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 12 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 7 := by
      by_contra hcon
      have hcon' : 8 ≤ c := by omega
      have hpow : (8 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 12 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 12 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 7 := by
      by_contra hcon
      have hcon' : 8 ≤ c := by omega
      have hpow : (8 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 12 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 12 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 37) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 8 := by
      by_contra hcon
      have hcon' : 9 ≤ c := by omega
      have hpow : (9 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 37) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 9 := by
      by_contra hcon
      have hcon' : 10 ≤ c := by omega
      have hpow : (10 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 13 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 13 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
  · right
    norm_num at hpb
    exact hpb
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 43) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 67) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 31) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 9 := by
      by_contra hcon
      have hcon' : 10 ≤ c := by omega
      have hpow : (10 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)

theorem chunk3 {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hlo : 102 ≤ b) (hhi : b < 152) :
    p = 31 ∨ p = 8191 := by
  interval_cases b
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 67) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 61) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 10 := by
      by_contra hcon
      have hcon' : 11 ≤ c := by omega
      have hpow : (11 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 14 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 43) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 31) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 11 := by
      by_contra hcon
      have hcon' : 12 ≤ c := by omega
      have hpow : (12 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 97) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 79) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 11 := by
      by_contra hcon
      have hcon' : 12 ≤ c := by omega
      have hpow : (12 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 11 := by
      by_contra hcon
      have hcon' : 12 ≤ c := by omega
      have hpow : (12 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 11 := by
      by_contra hcon
      have hcon' : 12 ≤ c := by omega
      have hpow : (12 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim

theorem chunk4 {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hlo : 152 ≤ b) (hhi : b < 202) :
    p = 31 ∨ p = 8191 := by
  interval_cases b
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 12 := by
      by_contra hcon
      have hcon' : 13 ≤ c := by omega
      have hpow : (13 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 67) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 37) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 15 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 15 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 31) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 151) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 13) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 16 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 16 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 16 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 16 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 16 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 16 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exfalso
    obtain ⟨hc4, h2l, hcp, hp31, hldvd⟩ :=
      necessary hp hb hc hl hl5 hpb hsum
    norm_num at hpb
    rw [hpb] at hc4 h2l hldvd hsum
    have hc_le : c ≤ 13 := by
      by_contra hcon
      have hcon' : 14 ≤ c := by omega
      have hpow : (14 : ℕ) ^ 4 ≤ c ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcon' 4
      norm_num at hpow
      omega
    have hl_le : l ≤ 16 := by
      by_contra hcon
      have hpow : (2 : ℕ) ^ 16 ≤ 2 ^ (l - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
    interval_cases l
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hldvd (by norm_num)
    · exact absurd hl (by norm_num)
    · interval_cases c <;>
        norm_num [Finset.sum_range_succ] at hsum
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
    · exact absurd hl (by norm_num)
  · exact (criterion hp hpb (q := 37) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 3) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 7) (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (criterion hp hpb (q := 19) (by norm_num) (by norm_num) (by norm_num)).elim

theorem finite_range {p b c l : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hhi : b < 202) :
    p = 31 ∨ p = 8191 := by
  by_cases h1 : b < 52
  · exact chunk1 hp hb hc hl hl5 hpb hsum (by omega) h1
  by_cases h2 : b < 102
  · exact chunk2 hp hb hc hl hl5 hpb hsum (by omega) h2
  by_cases h3 : b < 152
  · exact chunk3 hp hb hc hl hl5 hpb hsum (by omega) h3
  · exact chunk4 hp hb hc hl hl5 hpb hsum (by omega) hhi

/-- The stated step, restricted to
`b < 202`. Explicitly non-progress. -/
theorem h1_subcase (p b c l : ℕ)
    (hp : p.Prime) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hl : l.Prime) (hl5 : 5 ≤ l)
    (hpb : p = 1 + b + b ^ 2)
    (hsum : p = ∑ i ∈ Finset.range l, c ^ i)
    (hhi : b < 202) :
    p = 31 ∨ p = 8191 :=
  finite_range hp hb hc hl hl5 hpb hsum hhi

#print axioms criterion
#print axioms necessary
#print axioms family_seven
#print axioms chunk1
#print axioms chunk4
#print axioms finite_range
#print axioms h1_subcase

end OeisA361914
