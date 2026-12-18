/-
Left to Solve oeis-a087677.R2.H2 — residue-class SUBCASE,
honestly non-progress towards the full step.

Stated H2 (statement lines only, as dealt by the desk):
  ∀ n : ℕ, 7 ≤ n → n % 3 = 2 → ∀ C : ℝ,
    1 ≤ ((n : ℝ) - 3) * (1 - C) → ((n : ℝ) - 3) * (1 - C) ≤ 2 →
    ∃ k : ℕ, ∀ j : ℕ,
      ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
      2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

This file does NOT prove H2 in full.  It proves the subcase
n % 27 ∈ {2, 11, 14, 20, 26} (five of the nine residue classes
with n % 3 = 2), with some k ≤ 3 good.  The remaining residues
5, 8, 17, 23 (mod 27) and the full H2 are untouched.

Method: call k "bad" if some natural j has
1 ≤ (n-3)(j - C (n/3)^k) ≤ 2, and write θ_k for that quantity.
Between consecutive bad steps with witnesses j, j', the integer
D = n*j - 3*j' satisfies (n-3) D = n θ_k - 3 θ_{k+1}, hence
D ∈ {1, 2} (transition lemma below).  Step 0 is bad with j = 1,
so n - 3 j_1 = D_0 ≡ n ≡ 2 (mod 3), giving D_0 = 2 and
n = 3 j_1 + 2.  If n % 9 = 2 then 3 ∣ j_1, so
D_1 = n j_1 - 3 j_2 is divisible by 3, contradicting D_1 ∈ {1,2};
hence k = 1 or k = 2 is good.  If n % 27 = 14 (resp. 26) then
j_1 = 9m+4 (resp. 9m+8) for n = 27m+14 (resp. 27m+26), the
transition equation forces D_1 = 2 (resp. 1) and
j_2 = 81m^2+78m+18 (resp. 81m^2+150m+69), in both cases
3 ∣ j_2, so D_2 is divisible by 3, again a contradiction;
hence some k ≤ 3 is good.

No sorry / native_decide.  Independent work; handoffs/reviews/
upstream proof bodies not read.  Crowding unverified (desk
metadata carries no open-PR count).
-/
import Mathlib.Tactic

namespace A087677

/-- The stated H2, restated exactly. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 3 = 2 → ∀ C : ℝ,
    1 ≤ ((n : ℝ) - 3) * (1 - C) → ((n : ℝ) - 3) * (1 - C) ≤ 2 →
    ∃ k : ℕ, ∀ j : ℕ,
      ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
      2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

/-- `k` is good if no natural `j` puts `(n-3)(j - C (n/3)^k)` in `[1,2]`. -/
def Good (n : ℕ) (C : ℝ) (k : ℕ) : Prop :=
  ∀ j : ℕ,
    ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
    2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)

/-- Transition lemma: between consecutive bad steps with witnesses
`j` (at step `k`) and `j'` (at step `k+1`), the integer
`n*j - 3*j'` is 1 or 2. -/
theorem transition {n : ℕ} (hn : 8 ≤ n) {C : ℝ} {k j j' : ℕ}
    (h : 1 ≤ ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) ∧
      ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) ≤ 2)
    (h' : 1 ≤ ((n : ℝ) - 3) * ((j' : ℝ) - C * ((n : ℝ) / 3) ^ (k + 1)) ∧
      ((n : ℝ) - 3) * ((j' : ℝ) - C * ((n : ℝ) / 3) ^ (k + 1)) ≤ 2) :
    (n * j - 3 * j' : ℤ) = 1 ∨ (n * j - 3 * j' : ℤ) = 2 := by
  set D : ℤ := n * j - 3 * j' with hD
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ((n : ℝ) - 3) * (D : ℝ)
      = n * (((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k))
        - 3 * (((n : ℝ) - 3) * ((j' : ℝ) - C * ((n : ℝ) / 3) ^ (k + 1))) := by
    rw [pow_succ]
    simp only [hD]
    push_cast
    ring
  have hnθ1 : (n : ℝ) * 1 ≤ n * (((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)) :=
    mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hnθ2 : n * (((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k)) ≤ n * 2 :=
    mul_le_mul_of_nonneg_left h.2 (by positivity)
  have hbound1 : (n : ℝ) - 6 ≤ ((n : ℝ) - 3) * (D : ℝ) := by
    rw [key]; linarith [hnθ1, h'.2]
  have hbound2 : ((n : ℝ) - 3) * (D : ℝ) ≤ 2 * n - 3 := by
    rw [key]; linarith [hnθ2, h'.1]
  have hDpos : 0 < D := by
    by_contra hle
    push Not at hle
    have hnonpos : ((n : ℝ) - 3) * (D : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by exact_mod_cast hle)
    linarith
  have hDlt : D < 3 := by
    by_contra hge
    push Not at hge
    have hge' : ((n : ℝ) - 3) * 3 ≤ ((n : ℝ) - 3) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (by linarith)
    linarith
  omega

/-- A step that is not good has a bad witness. -/
theorem bad_of_not_good {n : ℕ} {C : ℝ} {k : ℕ} (h : ¬ Good n C k) :
    ∃ j : ℕ, 1 ≤ ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) ∧
      ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) ≤ 2 := by
  unfold Good at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by linarith [hj.1], by linarith [hj.2]⟩

/-- SUBCASE of H2 (non-progress): for `n % 27 ∈ {2, 11, 14, 20, 26}`,
some `k ≤ 3` is good. -/
theorem subcase_residues {n : ℕ} (hn : 7 ≤ n) (hn3 : n % 3 = 2)
    (hres : n % 27 = 2 ∨ n % 27 = 11 ∨ n % 27 = 14 ∨ n % 27 = 20 ∨
      n % 27 = 26)
    (C : ℝ) (hC1 : 1 ≤ ((n : ℝ) - 3) * (1 - C))
    (hC2 : ((n : ℝ) - 3) * (1 - C) ≤ 2) :
    ∃ k : ℕ, k ≤ 3 ∧ Good n C k := by
  have hn8 : 8 ≤ n := by omega
  by_cases hg1 : Good n C 1
  · exact ⟨1, by norm_num, hg1⟩
  by_cases hg2 : Good n C 2
  · exact ⟨2, by norm_num, hg2⟩
  by_cases hg3 : Good n C 3
  · exact ⟨3, le_rfl, hg3⟩
  obtain ⟨j1, hb1⟩ := bad_of_not_good hg1
  obtain ⟨j2, hb2⟩ := bad_of_not_good hg2
  obtain ⟨j3, hb3⟩ := bad_of_not_good hg3
  -- Step 0 is bad with witness j = 1.
  have hb0 : 1 ≤ ((n : ℝ) - 3) * ((1 : ℕ) - C * ((n : ℝ) / 3) ^ 0) ∧
      ((n : ℝ) - 3) * ((1 : ℕ) - C * ((n : ℝ) / 3) ^ 0) ≤ 2 := by
    simp only [pow_zero, Nat.cast_one, mul_one]
    exact ⟨hC1, hC2⟩
  have hD0 := transition hn8 hb0 hb1
  -- Hence n = 3 * j1 + 2.
  have hn_eq : n = 3 * j1 + 2 := by
    rcases hD0 with h | h <;> omega
  have hD1 := transition hn8 hb1 hb2
  -- Case n % 9 = 2 (residues 2, 11, 20 mod 27): 3 ∣ j1.
  have case_nine : n % 9 = 2 → False := by
    intro h9
    obtain ⟨a, ha⟩ : ∃ a, j1 = 3 * a := ⟨j1 / 3, by omega⟩
    subst ha
    have hfact : (n : ℤ) * ((3 * a : ℕ) : ℤ) - 3 * (j2 : ℤ) = 3 * ((n : ℤ) * (a : ℤ) - (j2 : ℤ)) := by
      push_cast; ring
    rcases hD1 with h | h <;> omega
  rcases hres with h | h | h | h | h
  · exact absurd (case_nine (by omega)) (by simp)
  · exact absurd (case_nine (by omega)) (by simp)
  · -- n % 27 = 14: j2 is divisible by 3.
    obtain ⟨m, hm⟩ : ∃ m, n = 27 * m + 14 := ⟨n / 27, by omega⟩
    have hj1 : j1 = 9 * m + 4 := by omega
    have hprod : (n : ℤ) * (j1 : ℤ) = 243 * m ^ 2 + 234 * m + 56 := by
      rw [hm, hj1]; push_cast; ring
    have hj2 : ∃ b, j2 = 3 * b := ⟨27 * m ^ 2 + 26 * m + 6, by
      have hj2int : (j2 : ℤ) = 81 * m ^ 2 + 78 * m + 18 := by
        rcases hD1 with hD | hD
        · have hD' : (n : ℤ) * (j1 : ℤ) - 3 * (j2 : ℤ) = 1 := by
            have := hD; linarith [this]
          omega
        · have : (n : ℤ) * (j1 : ℤ) - 3 * (j2 : ℤ) = 2 := by
            have := hD; linarith [this]
          linarith [hprod, this]
      have : (j2 : ℤ) = ((3 * (27 * m ^ 2 + 26 * m + 6) : ℕ) : ℤ) := by
        push_cast; linarith [hj2int]
      exact_mod_cast this⟩
    have hD2 := transition hn8 hb2 hb3
    obtain ⟨b, hb⟩ := hj2
    subst hb
    have hfact : (n : ℤ) * ((3 * b : ℕ) : ℤ) - 3 * (j3 : ℤ) = 3 * ((n : ℤ) * (b : ℤ) - (j3 : ℤ)) := by
      push_cast; ring
    rcases hD2 with hD | hD <;> omega
  · exact absurd (case_nine (by omega)) (by simp)
  · -- n % 27 = 26: j2 is divisible by 3.
    obtain ⟨m, hm⟩ : ∃ m, n = 27 * m + 26 := ⟨n / 27, by omega⟩
    have hj1 : j1 = 9 * m + 8 := by omega
    have hprod : (n : ℤ) * (j1 : ℤ) = 243 * m ^ 2 + 450 * m + 208 := by
      rw [hm, hj1]; push_cast; ring
    have hj2 : ∃ b, j2 = 3 * b := ⟨27 * m ^ 2 + 50 * m + 23, by
      have hj2int : (j2 : ℤ) = 81 * m ^ 2 + 150 * m + 69 := by
        rcases hD1 with hD | hD
        · have : (n : ℤ) * (j1 : ℤ) - 3 * (j2 : ℤ) = 1 := by
            have := hD; linarith [this]
          linarith [hprod, this]
        · have hD' : (n : ℤ) * (j1 : ℤ) - 3 * (j2 : ℤ) = 2 := by
            have := hD; linarith [this]
          omega
      have : (j2 : ℤ) = ((3 * (27 * m ^ 2 + 50 * m + 23) : ℕ) : ℤ) := by
        push_cast; linarith [hj2int]
      exact_mod_cast this⟩
    have hD2 := transition hn8 hb2 hb3
    obtain ⟨b, hb⟩ := hj2
    subst hb
    have hfact : (n : ℤ) * ((3 * b : ℕ) : ℤ) - 3 * (j3 : ℤ) = 3 * ((n : ℤ) * (b : ℤ) - (j3 : ℤ)) := by
      push_cast; ring
    rcases hD2 with hD | hD <;> omega

/-- The subcase in the exact shape of H2's conclusion (non-progress:
only for `n % 27 ∈ {2, 11, 14, 20, 26}`). -/
theorem H2_subcase : ∀ n : ℕ, 7 ≤ n → n % 3 = 2 →
    (n % 27 = 2 ∨ n % 27 = 11 ∨ n % 27 = 14 ∨ n % 27 = 20 ∨
      n % 27 = 26) →
    ∀ C : ℝ, 1 ≤ ((n : ℝ) - 3) * (1 - C) →
      ((n : ℝ) - 3) * (1 - C) ≤ 2 →
      ∃ k : ℕ, ∀ j : ℕ,
        ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) < 1 ∨
        2 < ((n : ℝ) - 3) * ((j : ℝ) - C * ((n : ℝ) / 3) ^ k) := by
  intro n hn hn3 hres C hC1 hC2
  obtain ⟨k, -, hk⟩ := subcase_residues hn hn3 hres C hC1 hC2
  exact ⟨k, hk⟩

end A087677

#print axioms A087677.subcase_residues
#print axioms A087677.H2_subcase
