import OMAReductions.R_oeis_a225053_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step oeis-a225053.R1.H1: hypothesis H1 of reduction oeis-a225053.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found no
-- proofs/oeis-a225053.R1.H1.lean on upstream main
-- (metadata-only code search), but a batch pull request for
-- this target (PR #222676) was created on 2026-12-07 and is
-- now closed without merging. The upstream proof body was
-- not read or copied; this is our own proof.
--
-- H1 := ∀ z : ℤ, tower 1 ≠ z ∧ tower 2 ≠ z
-- where tower 0 = 1 and tower (n + 1) = Real.exp (tower n),
-- so tower 1 = e and tower 2 = e^e. The general conjecture
-- that no power tower of e's is an integer remains open;
-- only the first two towers are handled here.
--
-- Proof: locate both towers between consecutive integers.
-- Mathlib's bounds 2.7182818283 < e < 2.7182818286 give
-- 2 < e < 3. For e^e, monotonicity of exp and
-- 19/7 < e < 11/4 reduce to 15 < exp (19/7) and
-- exp (11/4) < 16; raising to the seventh and fourth
-- powers turns these into the rational comparisons
-- 15^7 < 2.7182818283^19 and 2.7182818286^11 < 16^4,
-- which norm_num checks.

namespace OeisA225053H1

open OMA.S_oeis_a225053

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

end OeisA225053H1

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := by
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
    obtain ⟨hlo, hhi⟩ := OeisA225053H1.tower_two_bounds
    have h15 : (15 : ℝ) < z := by rw [← h]; exact hlo
    have h16 : (z : ℝ) < 16 := by rw [← h]; exact hhi
    have h15' : 15 < z := by exact_mod_cast h15
    have h16' : z < 16 := by exact_mod_cast h16
    omega
