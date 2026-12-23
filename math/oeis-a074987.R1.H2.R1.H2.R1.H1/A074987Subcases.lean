import Mathlib.Tactic
import Mathlib.Data.Nat.Totient

/-!
# oeis-a074987.R1.H2.R1.H2.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `n : ℕ` with `0 < n`,
`1806 ^ 2 ∣ n`, `¬ 8 ∣ n`,
`∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109,
113, 127, 163, 173, 193, 197, 257] : List ℕ),
p ∣ n → p ^ 2 ∣ n`, `¬ 27 ∣ n` and `13 ∣ n`,
there is `m ≠ n` with `m ≤ 2 * n` and
`Nat.totient m = Nat.totient n`.
Bounded audit found no elementary full proof.
Chosen under the user's 2026-12-23 easy-problem
steer.  Honestly non-progress subcases:

* swap criterion: if `n = 169 * u` with `0 < u`,
  `¬ 13 ∣ u` and `¬ 157 ∣ u`, then `m = 157 * u`
  works, since `Nat.totient 169 = 156 =
  Nat.totient 157` and both factors are coprime
  to `u`;
* conclusion under the stated hypotheses plus
  the extra conditions `¬ 2197 ∣ n` and
  `¬ 157 ∣ n` (the stated hypotheses give
  `169 ∣ n` from `13 ∣ n` and the list
  condition);
* necessary divisibility conditions forced by
  the stated hypotheses;
* an explicit example showing the subcase is
  non-vacuous.

The full H1 (without the extra conditions) is
untouched.  Explicitly non-progress.
Definitions standard (`Nat.totient`).
No `sorry`/`native_decide` (words in comment only).
-/

namespace A074987

theorem totient_169 : Nat.totient 169 = 156 := by
  have h := Nat.totient_prime_pow (p := 13) (by norm_num) (n := 2) (by norm_num)
  norm_num at h ⊢
  exact h

theorem totient_157 : Nat.totient 157 = 156 := by
  rw [Nat.totient_prime (by norm_num)]

theorem swap_criterion {u : ℕ} (hu : 0 < u)
    (h13 : ¬ 13 ∣ u) (h157 : ¬ 157 ∣ u) :
    ∃ m, m ≠ 169 * u ∧ m ≤ 2 * (169 * u) ∧
      Nat.totient m = Nat.totient (169 * u) := by
  refine ⟨157 * u, by omega, by omega, ?_⟩
  have hcop169 : Nat.Coprime 169 u := by
    have h : Nat.Coprime 13 u :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h13
    have := h.pow_left 2
    norm_num at this ⊢
    exact this
  have hcop157 : Nat.Coprime 157 u :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h157
  rw [Nat.totient_mul hcop157, Nat.totient_mul hcop169,
    totient_157, totient_169]

theorem h1_subcase {n : ℕ} (hn : 0 < n)
    (_h1806 : 1806 ^ 2 ∣ n) (_h8 : ¬ 8 ∣ n)
    (hlist : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109,
      113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n)
    (_h27 : ¬ 27 ∣ n) (h13 : 13 ∣ n)
    (h2197 : ¬ 2197 ∣ n) (h157 : ¬ 157 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧
      Nat.totient m = Nat.totient n := by
  have h169 : 169 ∣ n := hlist 13 (by simp) h13
  obtain ⟨u, rfl⟩ := h169
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · simp [h] at hn
    · exact h
  have h13u : ¬ 13 ∣ u := by
    rintro ⟨v, rfl⟩
    exact h2197 ⟨v, by ring⟩
  have h157u : ¬ 157 ∣ u := fun h =>
    h157 (dvd_mul_of_dvd_right h 169)
  exact swap_criterion hu h13u h157u

theorem necessary_of_hyps {n : ℕ} (_hn : 0 < n)
    (h1806 : 1806 ^ 2 ∣ n) (h8 : ¬ 8 ∣ n)
    (hlist : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109,
      113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n)
    (h27 : ¬ 27 ∣ n) (h13 : 13 ∣ n) :
    4 ∣ n ∧ 9 ∣ n ∧ 49 ∣ n ∧ 1849 ∣ n ∧ 169 ∣ n ∧
      ¬ 8 ∣ n ∧ ¬ 27 ∣ n := by
  have h169 : 169 ∣ n := hlist 13 (by simp) h13
  refine ⟨?_, ?_, ?_, ?_, h169, h8, h27⟩ <;>
    exact dvd_trans (by norm_num) h1806

theorem witness_pos {n m : ℕ} (hn : 0 < n)
    (h : Nat.totient m = Nat.totient n) : 0 < m := by
  by_contra hm
  interval_cases m
  simp at h
  have := Nat.totient_pos.mpr hn
  omega

set_option maxRecDepth 1000000 in
theorem example_nonvacuous :
    0 < 1806 ^ 2 * 169 ∧
    1806 ^ 2 ∣ 1806 ^ 2 * 169 ∧
    ¬ 8 ∣ 1806 ^ 2 * 169 ∧
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109,
      113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ 1806 ^ 2 * 169 → p ^ 2 ∣ 1806 ^ 2 * 169) ∧
    ¬ 27 ∣ 1806 ^ 2 * 169 ∧
    13 ∣ 1806 ^ 2 * 169 ∧
    ¬ 2197 ∣ 1806 ^ 2 * 169 ∧
    ¬ 157 ∣ 1806 ^ 2 * 169 := by
  decide +kernel

#print axioms totient_169
#print axioms totient_157
#print axioms swap_criterion
#print axioms h1_subcase
#print axioms necessary_of_hyps
#print axioms witness_pos
#print axioms example_nonvacuous

end A074987
