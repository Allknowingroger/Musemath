import Mathlib.Tactic

/-!
# Erdos307.erdos_307.R2.H1.R1.H1 — full proof

Stated H1: for coprime naturals `a b` with
`0 < b ≤ a`, `1 < l`,
`a ^ 2 + b ^ 2 < l * (a * b)`,
`b * c + a * d = a ^ 2 + b ^ 2`, and
`(l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c)`,
one has `c = b`.

Proved here in full, elementarily. If
`c < b`, coprimality forces `a ∣ b - c`,
hence `a = b = 1` and `c = 0`, contradicting
`l > 1` dividing `a` or `b`. Otherwise
`c = b + a * t` and `d + b * t = a`; for
`t > 0` the size hypothesis gives
`b * t ≤ a < l * b`, so `t < l`, while the
divisibility hypothesis and coprimality give
`l ∣ t`, a contradiction. Hence `t = 0`.
No `sorry`/`admit`/`native_decide` (words in
this comment only).
-/

namespace Erdos307H1

theorem h1 : ∀ a b c d l : ℕ, a.Coprime b →
    0 < b → b ≤ a → 1 < l →
    a ^ 2 + b ^ 2 < l * (a * b) →
    b * c + a * d = a ^ 2 + b ^ 2 →
    ((l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c)) →
    c = b := by
  intro a b c d l hcop hb hba hl hsize heq hdiv
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha2 : a ^ 2 = a * a := by ring
  have hb2 : b ^ 2 = b * b := by ring
  rcases lt_or_ge c b with hcb | hcb
  · -- c < b forces a = b = 1, c = 0.
    have hbc : b * c < b * b := by
      apply Nat.mul_lt_mul_of_pos_left hcb hb
    have hd : a < d := by
      by_contra hcon
      have hcon : d ≤ a := by omega
      have had : a * d ≤ a * a :=
        Nat.mul_le_mul_left a hcon
      omega
    have key : b * (b - c) = a * (d - a) := by
      rw [Nat.mul_sub_left_distrib,
        Nat.mul_sub_left_distrib]
      omega
    have hdvd : a ∣ b - c := by
      apply hcop.dvd_of_dvd_mul_left
      rw [key]
      exact Dvd.intro _ rfl
    obtain ⟨s, hs⟩ := hdvd
    have hspos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs
        omega
      · exact h
    have hbc_le : b - c ≤ a := by omega
    have hs1 : s = 1 := by
      by_contra hcon
      have hs2 : 2 ≤ s := by omega
      have : a * 2 ≤ a * s :=
        Nat.mul_le_mul_left a hs2
      omega
    rw [hs1, mul_one] at hs
    have hab : a = b := by omega
    have hc0 : c = 0 := by omega
    subst hab
    have ha1 : a = 1 := by
      have h := hcop
      rw [Nat.coprime_self] at h
      exact h
    rcases hdiv with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rw [ha1] at h1 <;>
      have := Nat.le_of_dvd (by norm_num) h1 <;>
      omega
  · -- c ≥ b: write c = b + u, then u = a * t.
    obtain ⟨u, rfl⟩ : ∃ u, c = b + u :=
      ⟨c - b, by omega⟩
    have hbu : b * u + a * d = a * a := by
      have h1 : b * (b + u) = b * b + b * u := by
        rw [Nat.mul_add]
      omega
    have hdle : d ≤ a := by
      by_contra hcon
      have hcon : a < d := by omega
      have had : a * a < a * d := by
        apply Nat.mul_lt_mul_of_pos_left hcon ha
      omega
    obtain ⟨v, hv⟩ : ∃ v, d + v = a :=
      ⟨a - d, by omega⟩
    have key : b * u = a * v := by
      have h1 : a * d + a * v = a * a := by
        rw [← Nat.mul_add, hv]
      omega
    have hdvd : a ∣ u := by
      apply hcop.dvd_of_dvd_mul_left
      rw [key]
      exact Dvd.intro _ rfl
    obtain ⟨t, ht⟩ := hdvd
    have hvt : v = b * t := by
      apply Nat.eq_of_mul_eq_mul_left ha
      have h1 : a * v = b * (a * t) := by
        rw [← key, ht]
      rw [h1]
      ring
    have hbt : b * t ≤ a := by omega
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0, mul_zero] at ht
      rw [ht, add_zero]
    · exfalso
      have halt : a < l * b := by
        have h1 : a * a < a * (l * b) := by
          have h2 : l * (a * b) = a * (l * b) := by
            ring
          have h3 : 0 < b * b :=
            Nat.mul_pos hb hb
          omega
        exact lt_of_mul_lt_mul_left h1 ha.le
      have htl : t < l := by
        have h1 : b * t < b * l := by
          have h2 : l * b = b * l := by ring
          omega
        exact lt_of_mul_lt_mul_left h1 hb.le
      have hlt : l ∣ t := by
        rcases hdiv with ⟨hla, hld⟩ | ⟨hlb, hlc⟩
        · have h1 : l ∣ b * t := by
            have h2 : a - d = b * t := by omega
            rw [← h2]
            exact Nat.dvd_sub hla hld
          exact (hcop.coprime_dvd_left hla).dvd_of_dvd_mul_left h1
        · have h1 : l ∣ a * t := by
            have h2 : b + u - b = a * t := by
              rw [ht]
              omega
            rw [← h2]
            exact Nat.dvd_sub hlc hlb
          exact (hcop.symm.coprime_dvd_left hlb).dvd_of_dvd_mul_left h1
      have := Nat.le_of_dvd htpos hlt
      omega

#print axioms h1

end Erdos307H1
