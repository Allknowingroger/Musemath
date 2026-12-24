import Mathlib.Tactic

/-!
# mse-214319.R1.H1 — subcases (explicitly non-progress)

Stated step H1: for every `n` with `3 ≤ n` and
`Even n`, `2 ^ n ≤ 7 ^ n % 4 ^ n`.
Genuine-solve steer: eight scout batches;
structural candidates (oeis-a037065 digit-raised
prime, oeis-a064591 odd-perfect variant,
Erdos931 prime-factor intervals, Wieferich step,
oeis-a339907 Carmichael totient ratio) analysed/
searched with no elementary full proof. The chosen
target itself: a remainder below `2 ^ n` would give
an exponential Diophantine approximation
`|(7/4) ^ n - q| < (1/2) ^ n`, with no elementary
closure found. Honestly non-progress subcases:

* conclusion for even `4 ≤ n ≤ 4002`, by a
  2000-entry kernel-checked table in eight chunks
  of 250, using an own binary `powmod` function
  proved equal to `7 ^ n % 4 ^ n`;
* criterion: any decomposition
  `7 ^ n = q * 4 ^ n + r` with `r < 4 ^ n` and
  `2 ^ n ≤ r` gives the conclusion;
* necessary conditions: for even `n ≥ 2` the
  remainder is odd and congruent to `1` mod `8`.

Full H1 untouched. Explicitly non-progress.
No `sorry`/`native_decide` (words in comment only).
-/

namespace Mse214319H1

/-- Binary modular exponentiation, proved correct below. -/
def powmod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let r := powmod b (e / 2) m
    if e % 2 = 0 then r * r % m else b * (r * r) % m
termination_by e
decreasing_by omega

theorem powmod_eq (b m : ℕ) : ∀ e : ℕ, powmod b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold powmod
    by_cases he : e = 0
    · simp [he]
    · have hpos : 0 < e := Nat.pos_of_ne_zero he
      have hlt : e / 2 < e := Nat.div_lt_self hpos (by norm_num)
      rw [if_neg he]
      dsimp only
      rw [ih (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · rw [if_pos hpar]
        have he2 : e = (e / 2) * 2 := by omega
        have hmod : (b ^ (e / 2) % m) * (b ^ (e / 2) % m) ≡ b ^ e [MOD m] := by
          nth_rewrite 3 [he2]
          rw [pow_mul, sq]
          exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
        exact hmod
      · rw [if_neg hpar]
        have he2 : e = (e / 2) * 2 + 1 := by omega
        have hmod : b * ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) ≡ b ^ e [MOD m] := by
          nth_rewrite 3 [he2]
          rw [pow_succ, pow_mul]
          have h := (Nat.mod_modEq (b ^ (e / 2)) m).mul (Nat.mod_modEq (b ^ (e / 2)) m)
          have h2 := (Nat.ModEq.refl b).mul h
          convert h2 using 1 <;> ring
        exact hmod

/-- Table entry `i` checks the conclusion at `n = 4 + 2 * i`. -/
def checkEntry (i : ℕ) : Bool :=
  let n := 4 + 2 * i
  decide (2 ^ n ≤ powmod 7 n (4 ^ n))

set_option maxRecDepth 100000 in
theorem table_chunk0 : (List.range' 0 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk1 : (List.range' 250 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk2 : (List.range' 500 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk3 : (List.range' 750 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk4 : (List.range' 1000 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk5 : (List.range' 1250 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk6 : (List.range' 1500 250).all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_chunk7 : (List.range' 1750 250).all checkEntry = true := by
  decide +kernel

theorem entry_spec {i : ℕ} (h : checkEntry i = true) :
    2 ^ (4 + 2 * i) ≤ 7 ^ (4 + 2 * i) % 4 ^ (4 + 2 * i) := by
  unfold checkEntry at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  rwa [powmod_eq] at h

theorem check_of_lt {i : ℕ} (hi : i < 2000) : checkEntry i = true := by
  have key : ∀ {s : ℕ}, (List.range' s 250).all checkEntry = true →
      s ≤ i → i < s + 250 → checkEntry i = true := by
    intro s hall hs hi'
    rw [List.all_eq_true] at hall
    exact hall i (List.mem_range'.mpr ⟨i - s, by omega, by omega⟩)
  have hdiv : i / 250 < 8 := by omega
  interval_cases h : i / 250
  · exact key table_chunk0 (by omega) (by omega)
  · exact key table_chunk1 (by omega) (by omega)
  · exact key table_chunk2 (by omega) (by omega)
  · exact key table_chunk3 (by omega) (by omega)
  · exact key table_chunk4 (by omega) (by omega)
  · exact key table_chunk5 (by omega) (by omega)
  · exact key table_chunk6 (by omega) (by omega)
  · exact key table_chunk7 (by omega) (by omega)

/-- Conclusion in the finite range: even `4 ≤ n ≤ 4002`. -/
theorem finite_range (n : ℕ) (h4 : 4 ≤ n) (h4002 : n ≤ 4002)
    (heven : Even n) : 2 ^ n ≤ 7 ^ n % 4 ^ n := by
  obtain ⟨m, hm⟩ := heven
  have hi : m - 2 < 2000 := by omega
  have h := entry_spec (check_of_lt hi)
  have hn : 4 + 2 * (m - 2) = n := by omega
  rwa [hn] at h

/-- Criterion: a decomposition with large enough remainder. -/
theorem criterion (n q r : ℕ) (hdecomp : 7 ^ n = q * 4 ^ n + r)
    (hr : r < 4 ^ n) (hge : 2 ^ n ≤ r) : 2 ^ n ≤ 7 ^ n % 4 ^ n := by
  have hmod : 7 ^ n % 4 ^ n = r := by
    rw [hdecomp, Nat.mul_comm q (4 ^ n), Nat.add_comm (4 ^ n * q) r,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  omega

/-- Necessary conditions: the remainder is `1` mod `8`, hence odd. -/
theorem necessary_of_witness (n : ℕ) (h2 : 2 ≤ n) (heven : Even n) :
    (7 ^ n % 4 ^ n) % 8 = 1 ∧ Odd (7 ^ n % 4 ^ n) := by
  obtain ⟨m, hm⟩ := heven
  have hdvd : 8 ∣ 4 ^ n := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk, pow_add]
    exact ⟨2 * 4 ^ k, by ring⟩
  have hmod : (7 ^ n % 4 ^ n) % 8 = 7 ^ n % 8 := Nat.mod_mod_of_dvd _ hdvd
  have h7 : 7 ^ n % 8 = 1 := by
    have h49 : (49 : ℕ) ≡ 1 [MOD 8] := by decide
    have hpow : (49 : ℕ) ^ m ≡ 1 [MOD 8] := by
      simpa using h49.pow m
    have hn : 7 ^ n = 49 ^ m := by
      rw [hm, ← two_mul, pow_mul]
      congr 1
    rw [hn]
    exact hpow
  constructor
  · rw [hmod, h7]
  · rw [Nat.odd_iff]
    have : (7 ^ n % 4 ^ n) % 2 = 1 := by
      have h8 : (7 ^ n % 4 ^ n) % 8 = 1 := by rw [hmod, h7]
      omega
    exact this

/-- The H1 conclusion in the finite range (non-progress subcase). -/
theorem h1_subcase (n : ℕ) (h3 : 3 ≤ n) (heven : Even n)
    (h4002 : n ≤ 4002) : 2 ^ n ≤ 7 ^ n % 4 ^ n := by
  have h4 : 4 ≤ n := by
    rcases heven with ⟨m, hm⟩
    omega
  exact finite_range n h4 h4002 heven

end Mse214319H1

#print axioms Mse214319H1.powmod_eq
#print axioms Mse214319H1.finite_range
#print axioms Mse214319H1.criterion
#print axioms Mse214319H1.necessary_of_witness
#print axioms Mse214319H1.h1_subcase
#print axioms Mse214319H1.table_chunk0
