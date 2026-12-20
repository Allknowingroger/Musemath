import Mathlib.Tactic

/-!
# mo-144208.R1.H4.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated step H1: for `4 ≤ b`, `b < c`, `c + 2 ≤ 2 * b` and
`n % 8 = 5`,
`(∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c`.

This file proves honestly non-progress subcases:

* a structural reduction modulo `32`: equality can hold
  only if `c` is odd and either `n % 32 = 13` with
  `b % 8 = 4`, or `n % 32 = 29` with `b % 8 = 0`.  Hence
  the stated inequality holds in every other case.  The
  proof works in `ZMod 32`: exponents `≥ 5` reduce modulo
  `8` (shifted into `8, …, 15`), a block of `32` consecutive
  `e`-th powers sums to `0` for odd `e` and to `16` for even
  `e`, the triangular number modulo `32` is determined by
  `n % 64`, and the resulting finite table
  (`R % 8 = 5`, `B, C < 8`) is kernel-checked;
* the stated inequality for `n ≤ 29` and `b ≤ 32`, where
  the surviving cases `n = 13, 29` are excluded by a
  64-entry modular-certificate table (moduli `11, 13, 17`),
  kernel-checked for validity and coverage.

The surviving congruence classes with larger `n` or `b`,
and hence the full H1, are untouched.  Explicitly
non-progress.  Definitions are standard.
-/

namespace Mo144208

open Finset

/-- The power sum over `Icc 1 n` as a range sum. -/
theorem sum_Icc_pow_eq_range (n c : ℕ) (hc : 0 < c) :
    ∑ k ∈ Finset.Icc 1 n, k ^ c = ∑ k ∈ Finset.range (n + 1), k ^ c := by
  induction n with
  | zero => simp [hc]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ _ _).symm

/-- Twice the triangular number. -/
theorem two_mul_sum_Icc_id (n : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 n, k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    nlinarith [ih]

/-- Eighth powers in `ZMod 32` are `0` or `1`. -/
theorem pow_eight_cases (x : ZMod 32) : x ^ 8 = 0 ∨ x ^ 8 = 1 := by
  revert x; decide

/-- If `x ^ 8 = 0` in `ZMod 32` then `x ^ 5 = 0`. -/
theorem pow_five_of_pow_eight_zero (x : ZMod 32) (h : x ^ 8 = 0) :
    x ^ 5 = 0 := by
  revert x; decide

/-- Exponents `≥ 5` in `ZMod 32` are unchanged by adding `8`. -/
theorem pow_add_eight (x : ZMod 32) {e : ℕ} (he : 5 ≤ e) :
    x ^ (e + 8) = x ^ e := by
  rw [pow_add]
  rcases pow_eight_cases x with h | h
  · have h5 : x ^ 5 = 0 := pow_five_of_pow_eight_zero x h
    have heq : x ^ e = 0 := by
      obtain ⟨d, rfl⟩ : ∃ d, e = 5 + d := ⟨e - 5, by omega⟩
      rw [pow_add, h5, zero_mul]
    rw [heq, zero_mul]
  · rw [h, mul_one]

/-- Exponents `≥ 5` in `ZMod 32` are unchanged by adding a
multiple of `8`. -/
theorem pow_add_eight_mul (x : ZMod 32) {e : ℕ} (he : 5 ≤ e) (m : ℕ) :
    x ^ (e + 8 * m) = x ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : e + 8 * (m + 1) = (e + 8 * m) + 8 := by ring
    rw [this, pow_add_eight x (by omega), ih]

/-- Exponent reduction in `ZMod 32`: for `e ≥ 5`,
`x ^ e = x ^ (e % 8 + 8)`. -/
theorem pow_reduce (x : ZMod 32) {e : ℕ} (he : 5 ≤ e) :
    x ^ e = x ^ (e % 8 + 8) := by
  rcases Nat.lt_or_ge e 8 with h | h
  · have : e % 8 + 8 = e + 8 := by omega
    rw [this, pow_add_eight x he]
  · have hdecomp : e = (e % 8 + 8) + 8 * (e / 8 - 1) := by omega
    conv_lhs => rw [hdecomp]
    exact pow_add_eight_mul x (by omega) _

/-- Exponent reduction when `x ^ 8 = 1` (no lower bound). -/
theorem pow_reduce_of_pow_eight_eq_one (x : ZMod 32) (hx : x ^ 8 = 1)
    (b : ℕ) : x ^ b = x ^ (b % 8 + 8) := by
  have hdecomp : b = b % 8 + 8 * (b / 8) := by omega
  conv_lhs => rw [hdecomp]
  rw [pow_add, pow_mul, hx, one_pow, mul_one, pow_add, hx, mul_one]

/-- A block of `32` consecutive `e`-th powers in `ZMod 32`,
for `8 ≤ e ≤ 15`, sums to `16` if `e` is even and `0` if
`e` is odd. -/
theorem block_sum {e : ℕ} (h1 : 8 ≤ e) (h2 : e ≤ 15) (a : ZMod 32) :
    ∑ i ∈ Finset.range 32, (a + i) ^ e = if Even e then 16 else 0 := by
  interval_cases e <;> revert a <;> decide

/-- The power sum in `ZMod 32` over `32 * u + r`, for
`r < 32` and `8 ≤ e ≤ 15`, reduces to the sum over `r`
plus `u` blocks. -/
theorem sum_range_block (u r e : ℕ) (hr : r < 32)
    (h1 : 8 ≤ e) (h2 : e ≤ 15) :
    ∑ k ∈ Finset.range (32 * u + r + 1), (k : ZMod 32) ^ e =
      (∑ k ∈ Finset.range (r + 1), (k : ZMod 32) ^ e) +
        (u : ZMod 32) * (if Even e then 16 else 0) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hsplit : 32 * (u + 1) + r + 1 = (32 * u + r + 1) + 32 := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hblock : ∑ i ∈ Finset.range 32,
        ((32 * u + r + 1 + i : ℕ) : ZMod 32) ^ e =
        if Even e then 16 else 0 := by
      have hcast : ∀ i : ℕ,
          ((32 * u + r + 1 + i : ℕ) : ZMod 32) =
            ((r + 1 : ℕ) : ZMod 32) + (i : ZMod 32) := by
        intro i
        push_cast
        simp [show (32 : ZMod 32) = 0 from rfl]
      rw [Finset.sum_congr rfl (fun i _ => by rw [hcast i])]
      exact block_sum h1 h2 _
    rw [hblock]
    push_cast
    ring

/-- The finite `ZMod 32` table: with `R % 8 = 5`, equality
forces the surviving congruence classes and `C` odd. -/
theorem structural_table :
    ∀ R ∈ Finset.range 64, ∀ B ∈ Finset.range 8, ∀ C ∈ Finset.range 8,
      R % 8 = 5 →
      ((R * (R + 1) / 2 : ℕ) : ZMod 32) ^ (B + 8) =
        (∑ k ∈ Finset.range (R % 32 + 1), (k : ZMod 32) ^ (C + 8)) +
          (if Even C then ((R / 32 : ℕ) : ZMod 32) * 16 else 0) →
      ((R % 32 = 13 ∧ B = 4) ∨ (R % 32 = 29 ∧ B = 0)) ∧ C % 2 = 1 := by
  decide

/-- Structural reduction (explicitly non-progress): under
the H1 hypotheses, equality forces `c` odd and
(`n % 32 = 13`, `b % 8 = 4`) or (`n % 32 = 29`,
`b % 8 = 0`). -/
theorem eq_forces {b c n : ℕ} (hb : 4 ≤ b) (hbc : b < c)
    (hc2 : c + 2 ≤ 2 * b) (hn : n % 8 = 5)
    (heq : (∑ k ∈ Finset.Icc 1 n, k) ^ b =
      ∑ k ∈ Finset.Icc 1 n, k ^ c) :
    ((n % 32 = 13 ∧ b % 8 = 4) ∨ (n % 32 = 29 ∧ b % 8 = 0)) ∧
      c % 2 = 1 := by
  set S := ∑ k ∈ Finset.Icc 1 n, k with hS
  set R := n % 64 with hR
  have hRlt : R < 64 := Nat.mod_lt _ (by norm_num)
  have hR8 : R % 8 = 5 := by omega
  -- Cast the equality to `ZMod 32`.
  have heq32 : (S : ZMod 32) ^ b =
      ∑ k ∈ Finset.range (n + 1), (k : ZMod 32) ^ c := by
    have h := congrArg (fun m : ℕ => (m : ZMod 32)) heq
    rw [sum_Icc_pow_eq_range n c (by omega)] at h
    push_cast at h
    rw [Nat.cast_sum] at h
    simpa [hS] using h
  -- The triangular number modulo `32` is determined by `n % 64`.
  have hScast : (S : ZMod 32) = ((R * (R + 1) / 2 : ℕ) : ZMod 32) := by
    obtain ⟨v, hv⟩ : ∃ v, n = R + 64 * v := ⟨n / 64, by omega⟩
    have hS2 : 2 * S = n * (n + 1) := two_mul_sum_Icc_id n
    have hR2 : 2 * (R * (R + 1) / 2) = R * (R + 1) := by
      have heven : Even (R * (R + 1)) := by
        rcases Nat.even_or_odd R with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (R + 1), by nlinarith [hm]⟩
        · exact ⟨R * (m + 1), by nlinarith [hm]⟩
      obtain ⟨m, hm⟩ := heven
      omega
    have hSeq : S = R * (R + 1) / 2 + 32 * (v * (2 * R + 1) + 64 * v ^ 2) := by
      nlinarith [hS2, hR2, hv]
    rw [hSeq]
    push_cast
    simp [show (32 : ZMod 32) = 0 from rfl]
  have hS8 : (S : ZMod 32) ^ 8 = 1 := by
    rw [hScast]
    have htab : ∀ R ∈ Finset.range 64, R % 8 = 5 →
        ((R * (R + 1) / 2 : ℕ) : ZMod 32) ^ 8 = 1 := by decide
    exact htab R (Finset.mem_range.mpr hRlt) hR8
  -- Reduce both sides to the finite table.
  have hLHS : (S : ZMod 32) ^ b =
      ((R * (R + 1) / 2 : ℕ) : ZMod 32) ^ (b % 8 + 8) := by
    rw [pow_reduce_of_pow_eight_eq_one _ hS8 b, hScast]
  have hRHS : ∑ k ∈ Finset.range (n + 1), (k : ZMod 32) ^ c =
      (∑ k ∈ Finset.range (R % 32 + 1), (k : ZMod 32) ^ (c % 8 + 8)) +
        (if Even (c % 8) then ((R / 32 : ℕ) : ZMod 32) * 16 else 0) := by
    have hterm : ∀ k : ℕ, (k : ZMod 32) ^ c = (k : ZMod 32) ^ (c % 8 + 8) :=
      fun k => pow_reduce _ (by omega)
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    have hndecomp : n = 32 * (n / 32) + n % 32 := by omega
    conv_lhs => rw [hndecomp]
    rw [sum_range_block (n / 32) (n % 32) (c % 8 + 8)
      (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)]
    have hR32 : n % 32 = R % 32 := by omega
    rw [hR32]
    congr 1
    by_cases hC : Even (c % 8)
    · have hCe : Even (c % 8 + 8) := by
        obtain ⟨m, hm⟩ := hC; exact ⟨m + 4, by omega⟩
      rw [if_pos hCe, if_pos hC]
      have hu : n / 32 = 2 * (n / 64) + R / 32 := by omega
      rw [hu]
      push_cast
      have h32 : (32 : ZMod 32) = 0 := rfl
      linear_combination ((n / 64 : ℕ) : ZMod 32) * h32
    · have hCe : ¬ Even (c % 8 + 8) := by
        intro h
        apply hC
        obtain ⟨m, hm⟩ := h
        exact ⟨m - 4, by omega⟩
      rw [if_neg hCe, if_neg hC, mul_zero]
  have htable_eq :
      ((R * (R + 1) / 2 : ℕ) : ZMod 32) ^ (b % 8 + 8) =
        (∑ k ∈ Finset.range (R % 32 + 1), (k : ZMod 32) ^ (c % 8 + 8)) +
          (if Even (c % 8) then ((R / 32 : ℕ) : ZMod 32) * 16 else 0) := by
    rw [← hLHS, heq32, hRHS]
  have hconcl := structural_table R (Finset.mem_range.mpr hRlt)
    (b % 8) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (c % 8) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    hR8 htable_eq
  obtain ⟨hcases, hCodd⟩ := hconcl
  constructor
  · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · omega

/-- The stated inequality holds outside the surviving
congruence classes (explicitly non-progress). -/
theorem h1_subcase_structural {b c n : ℕ} (hb : 4 ≤ b) (hbc : b < c)
    (hc2 : c + 2 ≤ 2 * b) (hn : n % 8 = 5)
    (hnot : ¬ (((n % 32 = 13 ∧ b % 8 = 4) ∨
      (n % 32 = 29 ∧ b % 8 = 0)) ∧ c % 2 = 1)) :
    (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c :=
  fun heq => hnot (eq_forces hb hbc hc2 hn heq)

/-- Modular certificates for the surviving finite cases
`n = 13, 29`, `b ≤ 32`: entries `(n, b, c, p)` with
`((n * (n + 1) / 2) ^ b) % p ≠ (∑ k ∈ Icc 1 n, k ^ c) % p`. -/
def certTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(13,4,5,11),
    (13,12,13,17),
    (13,12,15,11),
    (13,12,17,11),
    (13,12,19,11),
    (13,12,21,11),
    (13,20,21,11),
    (13,20,23,11),
    (13,20,25,11),
    (13,20,27,11),
    (13,20,29,11),
    (13,20,31,11),
    (13,20,33,11),
    (13,20,35,11),
    (13,20,37,11),
    (13,28,29,11),
    (13,28,31,11),
    (13,28,33,11),
    (13,28,35,11),
    (13,28,37,11),
    (13,28,39,11),
    (13,28,41,11),
    (13,28,43,11),
    (13,28,45,11),
    (13,28,47,11),
    (13,28,49,11),
    (13,28,51,11),
    (13,28,53,11),
    (29,8,9,11),
    (29,8,11,11),
    (29,8,13,11),
    (29,16,17,11),
    (29,16,19,11),
    (29,16,21,11),
    (29,16,23,11),
    (29,16,25,11),
    (29,16,27,11),
    (29,16,29,11),
    (29,24,25,11),
    (29,24,27,11),
    (29,24,29,11),
    (29,24,31,11),
    (29,24,33,11),
    (29,24,35,11),
    (29,24,37,11),
    (29,24,39,11),
    (29,24,41,11),
    (29,24,43,11),
    (29,24,45,11),
    (29,32,33,13),
    (29,32,35,11),
    (29,32,37,11),
    (29,32,39,11),
    (29,32,41,11),
    (29,32,43,13),
    (29,32,45,11),
    (29,32,47,11),
    (29,32,49,11),
    (29,32,51,11),
    (29,32,53,17),
    (29,32,55,11),
    (29,32,57,11),
    (29,32,59,11),
    (29,32,61,11)]

set_option maxRecDepth 1000000 in
/-- Every certificate in the table is valid. -/
theorem certTable_valid :
    ∀ e ∈ certTable,
      ((e.1 * (e.1 + 1) / 2) ^ e.2.1) % e.2.2.2 ≠
        (∑ k ∈ Finset.Icc 1 e.1, k ^ e.2.2.1) % e.2.2.2 := by
  decide

set_option maxRecDepth 1000000 in
/-- Coverage of the surviving cases at `n = 13`. -/
theorem certTable_coverage_13 :
    ∀ b ∈ Finset.range 33, ∀ c ∈ Finset.range 63,
      4 ≤ b → b < c → c + 2 ≤ 2 * b → b % 8 = 4 → c % 2 = 1 →
      ∃ p ∈ ([11, 13, 17] : List ℕ), (13, b, c, p) ∈ certTable := by
  decide

set_option maxRecDepth 1000000 in
/-- Coverage of the surviving cases at `n = 29`. -/
theorem certTable_coverage_29 :
    ∀ b ∈ Finset.range 33, ∀ c ∈ Finset.range 63,
      4 ≤ b → b < c → c + 2 ≤ 2 * b → b % 8 = 0 → c % 2 = 1 →
      ∃ p ∈ ([11, 13, 17] : List ℕ), (29, b, c, p) ∈ certTable := by
  decide

/-- The stated inequality for `n ≤ 29` and `b ≤ 32`
(explicitly non-progress finite range). -/
theorem h1_subcase_finite {b c n : ℕ} (hb : 4 ≤ b) (hbc : b < c)
    (hc2 : c + 2 ≤ 2 * b) (hn : n % 8 = 5)
    (hn29 : n ≤ 29) (hb32 : b ≤ 32) :
    (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  intro heq
  obtain ⟨hcases, hCodd⟩ := eq_forces hb hbc hc2 hn heq
  have hSsum : ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) / 2 := by
    have h2 := two_mul_sum_Icc_id n
    omega
  rcases hcases with ⟨hn32, hb8⟩ | ⟨hn32, hb8⟩
  · have hn13 : n = 13 := by omega
    obtain ⟨p, -, hp⟩ := certTable_coverage_13 b
      (Finset.mem_range.mpr (by omega)) c
      (Finset.mem_range.mpr (by omega)) hb hbc hc2 hb8 hCodd
    have hvalid := certTable_valid (13, b, c, p) hp
    simp only [] at hvalid
    rw [hn13] at heq hSsum
    rw [← hSsum, heq] at hvalid
    exact hvalid rfl
  · have hn29' : n = 29 := by omega
    obtain ⟨p, -, hp⟩ := certTable_coverage_29 b
      (Finset.mem_range.mpr (by omega)) c
      (Finset.mem_range.mpr (by omega)) hb hbc hc2 hb8 hCodd
    have hvalid := certTable_valid (29, b, c, p) hp
    simp only [] at hvalid
    rw [hn29'] at heq hSsum
    rw [← hSsum, heq] at hvalid
    exact hvalid rfl

end Mo144208

#print axioms Mo144208.eq_forces
#print axioms Mo144208.h1_subcase_structural
#print axioms Mo144208.h1_subcase_finite
#print axioms Mo144208.certTable_valid
#print axioms Mo144208.structural_table
