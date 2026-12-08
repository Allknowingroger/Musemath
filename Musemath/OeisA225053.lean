import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Left to Solve steps oeis-a225053.R1.H1 and oeis-a225053.R1.H2

OEIS A225053 concerns the second terms of the continued
fractions of the power towers `e, e^e, e^e^e, ...`. It is
conjectured, but unproved in general, that none of these
towers is an integer. This file proves hypothesis `H1` of
reduction `oeis-a225053.R1`: the first two towers are not
integers, i.e. for every integer `z`, `tower 1 ≠ z` and
`tower 2 ≠ z`, where `tower 0 = 1` and
`tower (n + 1) = Real.exp (tower n)`, so `tower 1 = e` and
`tower 2 = e^e`. It also proves hypothesis `H2`: the third
tower `tower 3 = e^(e^e) ≈ 3814279.104` is not an integer.
The remaining hypothesis (the open case of four or more
copies of `e`) is not proved here.

Problem pages: https://lefttosolve.com/p/oeis-a225053.R1.H1
and https://lefttosolve.com/p/oeis-a225053.R1.H2
Source sequence: https://oeis.org/A225053
Exact formal statement verified 2026-12-08 from
`reductions/oeis-a225053.R1.lean` and
`statements/oeis-a225053.lean` in
`lefttosolve2/open-math-agents` (reduction blob
`2d4e96b8676069350a1587cd6e47d088170ef387`, statement blob
`b513835dfbb2a245080a355e8e82ce3f5abcc89f`).

Proof idea: locate both towers between consecutive integers.
Mathlib's bounds `2.7182818283 < e < 2.7182818286` give
`2 < e < 3` directly. For `e^e`, monotonicity of `exp` and
`19/7 < e < 11/4` reduce to `15 < exp (19/7)` and
`exp (11/4) < 16`; raising to the seventh and fourth powers
turns these into the rational comparisons
`15^7 < 2.7182818283^19` and `2.7182818286^11 < 16^4`,
which `norm_num` checks.

Status note (2026-12-08): duplicate-disclosed. Checking
before proof work found no
`proofs/oeis-a225053.R1.H1.lean` on upstream
`lefttosolve2/open-math-agents` main (metadata-only code
search), but a batch pull request for this target
(PR #222676, by eltociear) was created on 2026-12-07 and is
now closed without merging. The upstream proof body was not
read or copied (metadata only: title, state and dates).
This is our own proof, a verified local proof for the
Musemath repository, not a claim to a new upstream solution.
No fork or upstream pull request has been opened from it.

For `H2`, locating `tower 3` between `3814279` and
`3814280` needs `e^e` to about eight decimals, since
`log 3814279 = 15.1542622140...` while
`e^e = 15.1542622414...`. We prove
`15.15426222 < e^e < 15.1542623` and then
`3814279 < e^(e^e) < 3814280` by splitting each exponent
into an integer part (bounded using Mathlib's
`2.7182818283 < e < 2.7182818286`) and a fractional part
in `[0, 1]` (bounded by a Taylor partial sum, with
`Real.exp_bound'` for the upper tail). The resulting
rational comparisons are checked by `norm_num`.

Status note for `H2` (2026-12-08): duplicate-disclosed.
Checking before proof work found no
`proofs/oeis-a225053.R1.H2.lean` on upstream main
(metadata-only code search for `a225053` returned only the
statement and reduction files); no upstream proof body
was read or copied. This is our own proof, not a claim to
a new upstream solution.
-/

namespace Musemath.OeisA225053

/-- The power tower of `n` copies of `e` (`tower 0 = 1`).
This replicates the upstream definition in
`OMA.S_oeis_a225053`. -/
noncomputable def tower : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.exp (tower n)

/-- `15 < exp (19 / 7)`, by raising to the seventh power. -/
private lemma fifteen_lt_exp : (15 : ℝ) < Real.exp (19 / 7) := by
  by_contra h
  push Not at h
  have hpow : Real.exp (19 / 7) ^ 7 ≤ (15 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h 7
  have heq : Real.exp (19 / 7) ^ 7 = Real.exp 1 ^ 19 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hgt : (2.7182818283 : ℝ) ^ 19 < Real.exp 1 ^ 19 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hnum : (15 : ℝ) ^ 7 < (2.7182818283 : ℝ) ^ 19 := by norm_num
  linarith

/-- `exp (11 / 4) < 16`, by raising to the fourth power. -/
private lemma exp_lt_sixteen : Real.exp (11 / 4) < (16 : ℝ) := by
  by_contra h
  push Not at h
  have hpow : (16 : ℝ) ^ 4 ≤ Real.exp (11 / 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  have heq : Real.exp (11 / 4) ^ 4 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hlt : Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.7182818286 : ℝ) ^ 11 < (16 : ℝ) ^ 4 := by norm_num
  linarith

/-- `15 < e^e < 16`. -/
private lemma tower_two_bounds : 15 < tower 2 ∧ tower 2 < 16 := by
  have h1 : (19 / 7 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 1 < (11 / 4 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · exact lt_trans fifteen_lt_exp (Real.exp_lt_exp.mpr h1)
  · exact lt_trans (Real.exp_lt_exp.mpr h2) exp_lt_sixteen

/-- Hypothesis `H1` of reduction `oeis-a225053.R1`: neither
`e` nor `e^e` is an integer. -/
theorem main : ∀ z : ℤ, tower 1 ≠ z ∧ tower 2 ≠ z := by
  intro z
  constructor
  · intro h
    have h2 : (2 : ℝ) < z := by
      rw [← h]; exact Real.exp_one_gt_two
    have h3 : (z : ℝ) < 3 := by
      rw [← h]; exact Real.exp_one_lt_three
    have h2' : 2 < z := by exact_mod_cast h2
    have h3' : z < 3 := by exact_mod_cast h3
    omega
  · intro h
    obtain ⟨hlo, hhi⟩ := tower_two_bounds
    have h15 : (15 : ℝ) < z := by rw [← h]; exact hlo
    have h16 : (z : ℝ) < 16 := by rw [← h]; exact hhi
    have h15' : 15 < z := by exact_mod_cast h15
    have h16' : z < 16 := by exact_mod_cast h16
    omega

/-- Lower bound for `exp (n + x)` from Mathlib's lower bound
for `e` and a Taylor partial sum for `exp x`. -/
private lemma exp_int_add_lower {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (k : ℕ) :
    (2.7182818283 : ℝ) ^ n *
        (∑ m ∈ Finset.range k, x ^ m / m.factorial) <
      Real.exp (n + x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_pos]
  have hsum_pos : 0 < ∑ m ∈ Finset.range k, x ^ m / m.factorial := by
    apply Finset.sum_pos'
    · intro m _
      positivity
    · exact ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have hpow : (2.7182818283 : ℝ) ^ n < Real.exp 1 ^ n :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hn.ne'
  have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  calc (2.7182818283 : ℝ) ^ n *
          (∑ m ∈ Finset.range k, x ^ m / m.factorial)
      < Real.exp 1 ^ n *
          (∑ m ∈ Finset.range k, x ^ m / m.factorial) :=
        mul_lt_mul_of_pos_right hpow hsum_pos
    _ ≤ Real.exp (n : ℝ) * Real.exp x := by
        rw [hexpn]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_le_exp_of_nonneg hx k) (by positivity)
    _ = Real.exp (n + x) := by rw [← Real.exp_add]

/-- Upper bound for `exp (n + x)` from Mathlib's upper bound
for `e` and a Taylor partial sum plus tail bound for
`exp x`, for `x ∈ [0, 1]`. -/
private lemma exp_int_add_upper {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 0 < k) :
    Real.exp (n + x) <
      (2.7182818286 : ℝ) ^ n *
        ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
          x ^ k * (k + 1) / (k.factorial * k)) := by
  have hpow : Real.exp 1 ^ n < (2.7182818286 : ℝ) ^ n :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hn.ne'
  have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; simp
  have htail_pos : 0 < (∑ m ∈ Finset.range k, x ^ m / m.factorial) +
      x ^ k * (k + 1) / (k.factorial * k) := by
    have h1 : (0 : ℝ) ≤ x ^ k * (k + 1) / (k.factorial * k) := by
      positivity
    have h2 : 0 < ∑ m ∈ Finset.range k, x ^ m / m.factorial := by
      apply Finset.sum_pos'
      · intro m _
        positivity
      · exact ⟨0, Finset.mem_range.mpr hk, by simp⟩
    linarith
  calc Real.exp (n + x) = Real.exp (n : ℝ) * Real.exp x := by
        rw [Real.exp_add]
    _ ≤ Real.exp 1 ^ n *
          ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
            x ^ k * (k + 1) / (k.factorial * k)) := by
        rw [hexpn]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_bound' hx0 hx1 hk) (by positivity)
    _ < (2.7182818286 : ℝ) ^ n *
          ((∑ m ∈ Finset.range k, x ^ m / m.factorial) +
            x ^ k * (k + 1) / (k.factorial * k)) :=
        mul_lt_mul_of_pos_right hpow htail_pos

/-- Tight bounds `15.15426222 < e^e < 15.1542623`. -/
private lemma tower_two_bounds_tight :
    15.15426222 < tower 2 ∧ tower 2 < 15.1542623 := by
  constructor
  · have h1 : Real.exp (2.7182818283 : ℝ) < tower 2 :=
      Real.exp_lt_exp.mpr Real.exp_one_gt_d9
    have h2 : (15.15426222 : ℝ) < Real.exp (2.7182818283 : ℝ) := by
      have h := exp_int_add_lower (n := 2) (by norm_num)
        (x := 0.7182818283) (by norm_num) 13
      have hnum : (15.15426222 : ℝ) <
          (2.7182818283 : ℝ) ^ 2 *
            (∑ m ∈ Finset.range 13,
              (0.7182818283 : ℝ) ^ m / m.factorial) := by
        norm_num [Finset.sum_range_succ]
      have heq : ((2 : ℕ) : ℝ) + 0.7182818283 = 2.7182818283 := by norm_num
      rw [heq] at h
      exact lt_trans hnum h
    exact lt_trans h2 h1
  · have h1 : tower 2 < Real.exp (2.7182818286 : ℝ) :=
      Real.exp_lt_exp.mpr Real.exp_one_lt_d9
    have h2 : Real.exp (2.7182818286 : ℝ) < 15.1542623 := by
      have h := exp_int_add_upper (n := 2) (by norm_num)
        (x := 0.7182818286) (by norm_num) (by norm_num)
        (k := 13) (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 2 *
            ((∑ m ∈ Finset.range 13,
              (0.7182818286 : ℝ) ^ m / m.factorial) +
              (0.7182818286 : ℝ) ^ 13 * (((13 : ℕ) : ℝ) + 1) /
                (Nat.factorial 13 * ((13 : ℕ) : ℝ))) < 15.1542623 := by
        norm_num [Finset.sum_range_succ]
      have heq : ((2 : ℕ) : ℝ) + 0.7182818286 = 2.7182818286 := by norm_num
      rw [heq] at h
      exact lt_trans h hnum
    exact lt_trans h1 h2

/-- `3814279 < e^(e^e) < 3814280`. -/
private lemma tower_three_bounds :
    3814279 < tower 3 ∧ tower 3 < 3814280 := by
  obtain ⟨hlo, hhi⟩ := tower_two_bounds_tight
  constructor
  · have h1 : Real.exp (15.15426222 : ℝ) < tower 3 :=
      Real.exp_lt_exp.mpr hlo
    have h2 : (3814279 : ℝ) < Real.exp (15.15426222 : ℝ) := by
      have h := exp_int_add_lower (n := 15) (by norm_num)
        (x := 0.15426222) (by norm_num) 9
      have hnum : (3814279 : ℝ) <
          (2.7182818283 : ℝ) ^ 15 *
            (∑ m ∈ Finset.range 9,
              (0.15426222 : ℝ) ^ m / m.factorial) := by
        norm_num [Finset.sum_range_succ]
      have heq : ((15 : ℕ) : ℝ) + 0.15426222 = 15.15426222 := by norm_num
      rw [heq] at h
      exact lt_trans hnum h
    exact lt_trans h2 h1
  · have h1 : tower 3 < Real.exp (15.1542623 : ℝ) :=
      Real.exp_lt_exp.mpr hhi
    have h2 : Real.exp (15.1542623 : ℝ) < 3814280 := by
      have h := exp_int_add_upper (n := 15) (by norm_num)
        (x := 0.1542623) (by norm_num) (by norm_num)
        (k := 9) (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 15 *
            ((∑ m ∈ Finset.range 9,
              (0.1542623 : ℝ) ^ m / m.factorial) +
              (0.1542623 : ℝ) ^ 9 * (((9 : ℕ) : ℝ) + 1) /
                (Nat.factorial 9 * ((9 : ℕ) : ℝ))) < 3814280 := by
        norm_num [Finset.sum_range_succ]
      have heq : ((15 : ℕ) : ℝ) + 0.1542623 = 15.1542623 := by norm_num
      rw [heq] at h
      exact lt_trans h hnum
    exact lt_trans h1 h2

/-- Hypothesis `H2` of reduction `oeis-a225053.R1`:
`e^(e^e)` is not an integer. -/
theorem main_h2 : ∀ z : ℤ, tower 3 ≠ z := by
  intro z h
  obtain ⟨hlo, hhi⟩ := tower_three_bounds
  have h1 : (3814279 : ℝ) < z := by rw [← h]; exact hlo
  have h2 : (z : ℝ) < 3814280 := by rw [← h]; exact hhi
  have h1' : 3814279 < z := by exact_mod_cast h1
  have h2' : z < 3814280 := by exact_mod_cast h2
  omega

end Musemath.OeisA225053

#print axioms Musemath.OeisA225053.main
#print axioms Musemath.OeisA225053.main_h2
