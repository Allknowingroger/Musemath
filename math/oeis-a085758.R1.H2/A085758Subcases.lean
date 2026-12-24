import Mathlib.Tactic

/-!
# oeis-a085758.R1.H2 — non-progress subcases

Stated H2: `∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m →
1764 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x`.

Proved here, explicitly non-progress: the conclusion whenever
`¬ 43 ^ 2 ∣ x`, by the totient-preserving transformation
`y = 43 * x / 42` if `43 ∤ x` and `y = 42 * x / 43` if `43`
divides `x` exactly once; and, under the extra hypothesis
`27 ∣ x`, the conclusion whenever `¬ 127 ^ 2 ∣ x`, by the
analogous `127`/`126` transformation.  The remaining case
`43 ^ 2 ∣ x` (without the extra hypotheses) is untouched, so
the full H2 is untouched.
No `sorry`/`admit`/`native_decide` in the proof.
-/

namespace A085758

/-- If `2, 3, 7` all divide `z`, then `φ (42 * z) = 42 * φ z`:
multiplying by each of `2, 3, 7` in turn multiplies the totient
by that prime, since the prime already divides the argument. -/
lemma totient_42_mul {z : ℕ} (h2 : 2 ∣ z) (h3 : 3 ∣ z) (h7 : 7 ∣ z) :
    Nat.totient (42 * z) = 42 * Nat.totient z := by
  have step7 : Nat.totient (42 * z) = 7 * Nat.totient (6 * z) := by
    have h : (42 : ℕ) * z = 7 * (6 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num) (Dvd.dvd.mul_left h7 6)]
  have step3 : Nat.totient (6 * z) = 3 * Nat.totient (2 * z) := by
    have h : (6 : ℕ) * z = 3 * (2 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num) (Dvd.dvd.mul_left h3 2)]
  have step2 : Nat.totient (2 * z) = 2 * Nat.totient z :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num) h2
  rw [step7, step3, step2]; ring

/-- If `2, 3, 7` all divide `z`, then `φ (126 * z) = 126 * φ z`. -/
lemma totient_126_mul {z : ℕ} (h2 : 2 ∣ z) (h3 : 3 ∣ z) (h7 : 7 ∣ z) :
    Nat.totient (126 * z) = 126 * Nat.totient z := by
  have step7 : Nat.totient (126 * z) = 7 * Nat.totient (18 * z) := by
    have h : (126 : ℕ) * z = 7 * (18 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num) (Dvd.dvd.mul_left h7 18)]
  have step3a : Nat.totient (18 * z) = 3 * Nat.totient (6 * z) := by
    have h : (18 : ℕ) * z = 3 * (6 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num) (Dvd.dvd.mul_left h3 6)]
  have step3b : Nat.totient (6 * z) = 3 * Nat.totient (2 * z) := by
    have h : (6 : ℕ) * z = 3 * (2 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num) (Dvd.dvd.mul_left h3 2)]
  have step2 : Nat.totient (2 * z) = 2 * Nat.totient z :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num) h2
  rw [step7, step3a, step3b, step2]; ring

/-- Forward `43` transformation: if `1764 ∣ x` and `43 ∤ x`,
then `y = 43 * x / 42` is a totient duplicate of `x`. -/
theorem criterion_43_not_dvd {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x) (h43 : ¬ 43 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  obtain ⟨t, ht⟩ := h1764
  -- `x = 42 * z` with `z = 42 * t`, so `2, 3, 7 ∣ z`.
  set z := 42 * t with hz
  have hx42 : x = 42 * z := by rw [ht, hz]; ring
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h => by omega)
  have h2 : 2 ∣ z := ⟨21 * t, by rw [hz]; ring⟩
  have h3 : 3 ∣ z := ⟨14 * t, by rw [hz]; ring⟩
  have h7 : 7 ∣ z := ⟨6 * t, by rw [hz]; ring⟩
  have h43z : ¬ 43 ∣ z := fun h => h43 (hx42 ▸ Dvd.dvd.mul_left h 42)
  refine ⟨43 * z, by positivity, ?_, ?_⟩
  · have hy : Nat.totient (43 * z) = 42 * Nat.totient z := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h43z]
    have hxz : Nat.totient x = 42 * Nat.totient z := by
      rw [hx42]; exact totient_42_mul h2 h3 h7
    rw [hy, ← hxz]; exact hphi
  · rw [hx42]
    intro h
    have : 43 * z = 42 * z := h
    omega

/-- Reverse `43` transformation: if `1764 ∣ x`, `43 ∣ x` and
`43 ∤ x / 43`, then `y = 42 * x / 43` is a totient duplicate. -/
theorem criterion_43_dvd_once {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x)
    (h43 : 43 ∣ x) (h43z : ¬ 43 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  obtain ⟨z, hz⟩ := h43
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h => by omega)
  have h43nz : ¬ 43 ∣ z := by
    intro h
    obtain ⟨w, hw⟩ := h
    apply h43z
    use w
    rw [hz, hw]; ring
  -- `1764 ∣ z`, since `1764 ∣ 43 * z` and `gcd 1764 43 = 1`.
  have h1764z : 1764 ∣ z := by
    have hcop : Nat.Coprime 1764 43 := by norm_num
    have h : 1764 ∣ 43 * z := hz ▸ h1764
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop h)
  obtain ⟨t, ht⟩ := h1764z
  have h2 : 2 ∣ z := ⟨882 * t, by rw [ht]; ring⟩
  have h3 : 3 ∣ z := ⟨588 * t, by rw [ht]; ring⟩
  have h7 : 7 ∣ z := ⟨252 * t, by rw [ht]; ring⟩
  refine ⟨42 * z, by positivity, ?_, ?_⟩
  · have hy : Nat.totient (42 * z) = 42 * Nat.totient z :=
      totient_42_mul h2 h3 h7
    have hxz : Nat.totient x = 42 * Nat.totient z := by
      rw [hz, Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h43nz]
    rw [hy, ← hxz]; exact hphi
  · rw [hz]
    intro h
    omega

/-- The H2 conclusion whenever `¬ 43 ^ 2 ∣ x`.  Explicitly
non-progress: the case `43 ^ 2 ∣ x` is untouched. -/
theorem criterion_43 {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x)
    (h43 : ¬ 43 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  by_cases h : 43 ∣ x
  · exact criterion_43_dvd_once hx hphi h1764 h h43
  · exact criterion_43_not_dvd hx hphi h1764 h

/-- Forward `127` transformation under the extra hypothesis
`27 ∣ x`: if also `127 ∤ x`, then `y = 127 * x / 126` is a
totient duplicate of `x`. -/
theorem criterion_127_not_dvd {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x) (h27 : 27 ∣ x)
    (h127 : ¬ 127 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  -- `x = 126 * z` with `2, 3, 7 ∣ z`: from `1764 ∣ x` write
  -- `x = 1764 * t = 126 * (14 * t)`, and `27 ∣ x` forces
  -- `3 ∣ 14 * t`, hence `3 ∣ t`.
  obtain ⟨t, ht⟩ := h1764
  have h3t : 3 ∣ t := by
    obtain ⟨w, hw⟩ := h27
    have h3 : 3 ∣ 196 * t := ⟨w, by omega⟩
    have hcop : Nat.Coprime 3 196 := by norm_num
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h3
  obtain ⟨s, hs⟩ := h3t
  set z := 42 * s with hz
  have hx126 : x = 126 * z := by rw [ht, hs, hz]; ring
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h => by omega)
  have h2 : 2 ∣ z := ⟨21 * s, by rw [hz]; ring⟩
  have h3 : 3 ∣ z := ⟨14 * s, by rw [hz]; ring⟩
  have h7 : 7 ∣ z := ⟨6 * s, by rw [hz]; ring⟩
  have h127z : ¬ 127 ∣ z := fun h => h127 (hx126 ▸ Dvd.dvd.mul_left h 126)
  refine ⟨127 * z, by positivity, ?_, ?_⟩
  · have hy : Nat.totient (127 * z) = 126 * Nat.totient z := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h127z]
    have hxz : Nat.totient x = 126 * Nat.totient z := by
      rw [hx126]; exact totient_126_mul h2 h3 h7
    rw [hy, ← hxz]; exact hphi
  · rw [hx126]
    intro h
    omega

/-- Reverse `127` transformation: if `1764 ∣ x`, `127 ∣ x` and
`127 ∤ x / 127`, then `y = 126 * x / 127` is a totient
duplicate.  (No `27 ∣ x` hypothesis is needed in this
direction.) -/
theorem criterion_127_dvd_once {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x)
    (h127 : 127 ∣ x) (h127z : ¬ 127 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  obtain ⟨z, hz⟩ := h127
  have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h => by omega)
  have h127nz : ¬ 127 ∣ z := by
    intro h
    obtain ⟨w, hw⟩ := h
    apply h127z
    use w
    rw [hz, hw]; ring
  have h1764z : 1764 ∣ z := by
    have hcop : Nat.Coprime 1764 127 := by norm_num
    have h : 1764 ∣ 127 * z := hz ▸ h1764
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h
  obtain ⟨t, ht⟩ := h1764z
  have h2 : 2 ∣ z := ⟨882 * t, by rw [ht]; ring⟩
  have h3 : 3 ∣ z := ⟨588 * t, by rw [ht]; ring⟩
  have h7 : 7 ∣ z := ⟨252 * t, by rw [ht]; ring⟩
  refine ⟨126 * z, by positivity, ?_, ?_⟩
  · have hy : Nat.totient (126 * z) = 126 * Nat.totient z :=
      totient_126_mul h2 h3 h7
    have hxz : Nat.totient x = 126 * Nat.totient z := by
      rw [hz, Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h127nz]
    rw [hy, ← hxz]; exact hphi
  · rw [hz]
    intro h
    omega

/-- The H2 conclusion under `27 ∣ x` whenever `¬ 127 ^ 2 ∣ x`.
Explicitly non-progress. -/
theorem criterion_127 {m x : ℕ} (hx : 0 < x)
    (hphi : Nat.totient x = 2 * m) (h1764 : 1764 ∣ x) (h27 : 27 ∣ x)
    (h127 : ¬ 127 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x := by
  by_cases h : 127 ∣ x
  · exact criterion_127_dvd_once hx hphi h1764 h h127
  · exact criterion_127_not_dvd hx hphi h1764 h27 h

/-- Necessary conditions on any witness. -/
theorem necessary_of_witness {m x y : ℕ} (hx : 1 < x)
    (hphi : Nat.totient x = 2 * m)
    (hy : 0 < y) (hphiy : Nat.totient y = 2 * m) (hyx : y ≠ x) :
    0 < m ∧ 2 * m < x ∧ Nat.totient y = Nat.totient x ∧
      (y < x ∨ x < y) := by
  have hlt : Nat.totient x < x := Nat.totient_lt x hx
  have hpos : 0 < Nat.totient x := Nat.totient_pos.mpr (by omega)
  refine ⟨by omega, by omega, by rw [hphiy, hphi], ?_⟩
  omega

/-- The H2 statement with the extra hypothesis `¬ 43 ^ 2 ∣ x`.
Explicitly non-progress: full H2 untouched. -/
theorem h2_subcase :
    ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
      ¬ 43 ^ 2 ∣ x →
      ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x :=
  fun _ _ hx hphi h1764 h43 => criterion_43 hx hphi h1764 h43

end A085758

#print axioms A085758.totient_42_mul
#print axioms A085758.totient_126_mul
#print axioms A085758.criterion_43
#print axioms A085758.criterion_127
#print axioms A085758.necessary_of_witness
#print axioms A085758.h2_subcase
