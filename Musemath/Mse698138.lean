import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Left to Solve mse-698138 — factor criterion for a twin prime pair

For each positive integer `k`, the two integers `6k - 1` and `6k + 1`
are both prime exactly when `k` is not of one of the four forms
`6ab + a + b`, `6ab - a - b`, `6ab + a - b`, `6ab - a + b`
with `a, b > 0`.

Problem page: https://lefttosolve.com/p/mse-698138
Source question: https://math.stackexchange.com/questions/698138
Exact formal statement verified 2026-12-08 from
`statements/mse-698138.lean` in statement PR #87318
(`lefttosolve2/open-math-agents`, head
28cf208c05d8a5fcad79787e5b82724da8cc256b, file blob
35687d43ec26af44ba1c68ab9d7655028e1ecb1a); that file is absent from
upstream main, as is `proofs/mse-698138.lean`.

Status note (2026-12-08): checking before proof work found that this
target already has an open upstream pull request
(`lefttosolve2/open-math-agents` PR #92649 by SulkBash), although the
proof was absent from upstream main at check time. This file is our
own proof, written without reading or copying that pull request's
proof code (the pull request metadata returned a short proof sketch
in its body, which was seen; no proof code was read or copied),
and is a verified local proof for the Musemath repository, not a
claim to a new upstream solution. No fork or
upstream pull request has been opened from it.

Proof idea: each excluded form makes one of `6k - 1`, `6k + 1` a
product of two integers `> 1`. Conversely, if one of them is not
prime it has a proper divisor `> 1`; neither factor can share the
factor `2` or `3` with a number of the form `6k ± 1`, so each factor
is itself of the form `6a ± 1` with `a > 0`, and expanding the
product puts `k` in one of the four excluded forms (the other sign
combinations land on the wrong residue mod `6`).
-/

namespace Musemath.Mse698138

/-- The excluded forms, exactly as in the upstream statement
(`OMA.S_mse_698138.excluded`). -/
def excluded (k : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
    (k = 6 * a * b + a + b ∨ k = 6 * a * b - a - b ∨
     k = 6 * a * b + a - b ∨ k = 6 * a * b - a + b)

/-- A product of two integers greater than `1` is not prime. -/
private lemma not_prime_mul {x y : ℤ} (hx : 1 < x) (hy : 1 < y) :
    ¬ Prime (x * y) := by
  intro h
  have hnat : Nat.Prime (x * y).natAbs := Int.prime_iff_natAbs_prime.mp h
  rw [Int.natAbs_mul] at hnat
  have hx2 : 2 ≤ x.natAbs := by
    have : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
    omega
  have hy2 : 2 ≤ y.natAbs := by
    have : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg (by omega)
    omega
  rcases hnat.eq_one_or_self_of_dvd x.natAbs (Dvd.intro _ rfl) with h1 | h1
  · omega
  · -- x.natAbs = x.natAbs * y.natAbs with both factors ≥ 2 is impossible.
    nlinarith [Nat.mul_le_mul_left x.natAbs hy2]

/-- A factor `x > 1` of a number of the form `6k ± 1` is itself of
the form `6a - 1` or `6a + 1` with `a > 0`: it cannot be divisible
by `2` or by `3`. -/
private lemma signed_of_dvd {x n k : ℤ} (hx : 1 < x) (hxn : x ∣ n)
    (hn : n = 6 * k - 1 ∨ n = 6 * k + 1) :
    ∃ a : ℤ, 0 < a ∧ (x = 6 * a - 1 ∨ x = 6 * a + 1) := by
  have h2 : ¬ (2 : ℤ) ∣ x := by
    intro h2x
    obtain ⟨e, he⟩ := dvd_trans h2x hxn
    rcases hn with hn | hn <;> omega
  have h3 : ¬ (3 : ℤ) ∣ x := by
    intro h3x
    obtain ⟨e, he⟩ := dvd_trans h3x hxn
    rcases hn with hn | hn <;> omega
  have hmod : x % 6 = 1 ∨ x % 6 = 5 := by omega
  rcases hmod with hmod | hmod
  · exact ⟨x / 6, by omega, Or.inr (by omega)⟩
  · exact ⟨(x + 1) / 6, by omega, Or.inl (by omega)⟩

/-- If `n = 6k ± 1` with `n > 1` is not prime, then `n` is a product
of two integers of the form `6a ± 1`, `6b ± 1` with `a, b > 0`. -/
private lemma factorise_of_not_prime {n k : ℤ} (hn1 : 1 < n)
    (hn : n = 6 * k - 1 ∨ n = 6 * k + 1) (hnot : ¬ Prime n) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      ((n = (6 * a - 1) * (6 * b - 1) ∨ n = (6 * a - 1) * (6 * b + 1)) ∨
       (n = (6 * a + 1) * (6 * b - 1) ∨ n = (6 * a + 1) * (6 * b + 1))) := by
  have hnat : ¬ Nat.Prime n.natAbs := fun h =>
    hnot (Int.prime_iff_natAbs_prime.mpr h)
  have hnabs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  have hN : 2 ≤ n.natAbs := by omega
  obtain ⟨m, hmdvd, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hN hnat
  obtain ⟨t, ht⟩ := hmdvd
  have ht2 : 2 ≤ t := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h | h | h
    · rw [h] at ht; simp at ht; omega
    · rw [h] at ht; simp at ht; omega
    · exact h
  -- The two natural factors, viewed in ℤ.
  set x : ℤ := (m : ℤ) with hx
  set y : ℤ := (t : ℤ) with hy
  have hx1 : 1 < x := by rw [hx]; exact_mod_cast (show 1 < m by omega)
  have hy1 : 1 < y := by rw [hy]; exact_mod_cast (show 1 < t by omega)
  have hxy : x * y = n := by
    have : ((m * t : ℕ) : ℤ) = n := by rw [← ht]; exact hnabs
    exact_mod_cast this
  obtain ⟨a, ha, hxa⟩ := signed_of_dvd hx1 ⟨y, hxy.symm⟩ hn
  obtain ⟨b, hb, hyb⟩ := signed_of_dvd hy1 ⟨x, by rw [mul_comm]; exact hxy.symm⟩ hn
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hxa with hxa | hxa <;> rcases hyb with hyb | hyb
  · exact Or.inl (Or.inl (by rw [← hxy, hxa, hyb]))
  · exact Or.inl (Or.inr (by rw [← hxy, hxa, hyb]))
  · exact Or.inr (Or.inl (by rw [← hxy, hxa, hyb]))
  · exact Or.inr (Or.inr (by rw [← hxy, hxa, hyb]))

theorem main : ∀ (k : ℤ) (hk : 0 < k),
    (Prime (6 * k - 1) ∧ Prime (6 * k + 1)) ↔ ¬ excluded k := by
  intro k hk
  constructor
  · rintro ⟨hminus, hplus⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · exact not_prime_mul (x := 6 * a + 1) (y := 6 * b + 1) (by omega) (by omega)
        (by have : 6 * k + 1 = (6 * a + 1) * (6 * b + 1) := by rw [h]; ring
            rwa [this] at hplus)
    · exact not_prime_mul (x := 6 * a - 1) (y := 6 * b - 1) (by omega) (by omega)
        (by have : 6 * k + 1 = (6 * a - 1) * (6 * b - 1) := by rw [h]; ring
            rwa [this] at hplus)
    · exact not_prime_mul (x := 6 * a - 1) (y := 6 * b + 1) (by omega) (by omega)
        (by have : 6 * k - 1 = (6 * a - 1) * (6 * b + 1) := by rw [h]; ring
            rwa [this] at hminus)
    · exact not_prime_mul (x := 6 * a + 1) (y := 6 * b - 1) (by omega) (by omega)
        (by have : 6 * k - 1 = (6 * a + 1) * (6 * b - 1) := by rw [h]; ring
            rwa [this] at hminus)
  · intro hnex
    constructor
    · by_contra hnot
      apply hnex
      obtain ⟨a, b, ha, hb, (h | h) | (h | h)⟩ :=
        factorise_of_not_prime (n := 6 * k - 1) (k := k) (by omega) (Or.inl rfl) hnot
      · -- (6a-1)(6b-1) ≡ 1 (mod 6), but 6k-1 ≡ 5 (mod 6).
        have hexp : 6 * k - 1 = 6 * (6 * a * b) - 6 * a - 6 * b + 1 := by
          rw [h]; ring
        omega
      · have hexp : 6 * k - 1 = 6 * (6 * a * b) + 6 * a - 6 * b - 1 := by
          rw [h]; ring
        exact ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · have hexp : 6 * k - 1 = 6 * (6 * a * b) - 6 * a + 6 * b - 1 := by
          rw [h]; ring
        exact ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inr (by omega)))⟩
      · -- (6a+1)(6b+1) ≡ 1 (mod 6), but 6k-1 ≡ 5 (mod 6).
        have hexp : 6 * k - 1 = 6 * (6 * a * b) + 6 * a + 6 * b + 1 := by
          rw [h]; ring
        omega
    · by_contra hnot
      apply hnex
      obtain ⟨a, b, ha, hb, (h | h) | (h | h)⟩ :=
        factorise_of_not_prime (n := 6 * k + 1) (k := k) (by omega) (Or.inr rfl) hnot
      · have hexp : 6 * k + 1 = 6 * (6 * a * b) - 6 * a - 6 * b + 1 := by
          rw [h]; ring
        exact ⟨a, b, ha, hb, Or.inr (Or.inl (by omega))⟩
      · -- (6a-1)(6b+1) ≡ 5 (mod 6), but 6k+1 ≡ 1 (mod 6).
        have hexp : 6 * k + 1 = 6 * (6 * a * b) + 6 * a - 6 * b - 1 := by
          rw [h]; ring
        omega
      · -- (6a+1)(6b-1) ≡ 5 (mod 6), but 6k+1 ≡ 1 (mod 6).
        have hexp : 6 * k + 1 = 6 * (6 * a * b) - 6 * a + 6 * b - 1 := by
          rw [h]; ring
        omega
      · have hexp : 6 * k + 1 = 6 * (6 * a * b) + 6 * a + 6 * b + 1 := by
          rw [h]; ring
        exact ⟨a, b, ha, hb, Or.inl (by omega)⟩

end Musemath.Mse698138
