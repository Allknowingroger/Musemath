import Mathlib.Tactic

/-!
# oeis-a007374.R1.H1.R2.H1 — non-progress subcases

Stated H1: `∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ 16 ∣ x →
(∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) →
q ∣ x → q ^ 2 ∣ x) → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧
y.totient = x.totient`.

Proved here, explicitly non-progress: the conclusion whenever at
least one of the primes `5, 13, 29, 173, 3613` does not divide
`x`, by the totient-preserving forward transformation
`y = q * x / (q - 1)` (note `q - 1 = 4, 12, 28, 172, 3612`
respectively, and in each case `x = (q - 1) * z` with every prime
factor of `q - 1` dividing `z`, so `φ ((q - 1) * z) = (q - 1) * φ z`
while `φ (q * z) = (q - 1) * φ z` since `q ∤ z`).  These are all
the primes `q = 4 * s + 1` with `s` a squarefree product of a
subset of `{3, 7, 43}`.  Also proved: under the extra hypothesis
`27 ∣ x`, the conclusion whenever `¬ 37 ^ 2 ∣ x`, by the
analogous `37`/`36` transformation; and the necessary condition that in the
remaining case all five primes `5, 13, 29, 173, 3613` divide `x`
and hence, by the stated hypothesis, their squares divide `x`.
The remaining case (all five squared dividing `x`) is untouched,
so the full H1 is untouched.
No `sorry`/`admit`/`native_decide` in the proof.
-/

namespace A007374

/-- Multiplying by a prime already dividing the argument
multiplies the totient by that prime, iterated over a list of
prime factors: if `2 ∣ z` then `φ (4 * z) = 4 * φ z`. -/
lemma totient_4_mul {z : ℕ} (h2 : 2 ∣ z) :
    Nat.totient (4 * z) = 4 * Nat.totient z := by
  have step2a : Nat.totient (4 * z) = 2 * Nat.totient (2 * z) := by
    have h : (4 : ℕ) * z = 2 * (2 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h2 2)]
  have step2b : Nat.totient (2 * z) = 2 * Nat.totient z :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num) h2
  rw [step2a, step2b]; ring

/-- If `2, 3 ∣ z` then `φ (12 * z) = 12 * φ z`. -/
lemma totient_12_mul {z : ℕ} (h2 : 2 ∣ z) (h3 : 3 ∣ z) :
    Nat.totient (12 * z) = 12 * Nat.totient z := by
  have step3 : Nat.totient (12 * z) = 3 * Nat.totient (4 * z) := by
    have h : (12 : ℕ) * z = 3 * (4 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h3 4)]
  rw [step3, totient_4_mul h2]; ring

/-- If `2, 7 ∣ z` then `φ (28 * z) = 28 * φ z`. -/
lemma totient_28_mul {z : ℕ} (h2 : 2 ∣ z) (h7 : 7 ∣ z) :
    Nat.totient (28 * z) = 28 * Nat.totient z := by
  have step7 : Nat.totient (28 * z) = 7 * Nat.totient (4 * z) := by
    have h : (28 : ℕ) * z = 7 * (4 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h7 4)]
  rw [step7, totient_4_mul h2]; ring

/-- If `2, 43 ∣ z` then `φ (172 * z) = 172 * φ z`. -/
lemma totient_172_mul {z : ℕ} (h2 : 2 ∣ z) (h43 : 43 ∣ z) :
    Nat.totient (172 * z) = 172 * Nat.totient z := by
  have step43 : Nat.totient (172 * z) = 43 * Nat.totient (4 * z) := by
    have h : (172 : ℕ) * z = 43 * (4 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h43 4)]
  rw [step43, totient_4_mul h2]; ring

/-- If `2, 3, 7, 43 ∣ z` then `φ (3612 * z) = 3612 * φ z`. -/
lemma totient_3612_mul {z : ℕ} (h2 : 2 ∣ z) (h3 : 3 ∣ z)
    (h7 : 7 ∣ z) (h43 : 43 ∣ z) :
    Nat.totient (3612 * z) = 3612 * Nat.totient z := by
  have step43 : Nat.totient (3612 * z) = 43 * Nat.totient (84 * z) := by
    have h : (3612 : ℕ) * z = 43 * (84 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h43 84)]
  have step7 : Nat.totient (84 * z) = 7 * Nat.totient (12 * z) := by
    have h : (84 : ℕ) * z = 7 * (12 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h7 12)]
  rw [step43, step7, totient_12_mul h2 h3]; ring

/-- If `2, 3 ∣ z` then `φ (36 * z) = 36 * φ z`. -/
lemma totient_36_mul {z : ℕ} (h2 : 2 ∣ z) (h3 : 3 ∣ z) :
    Nat.totient (36 * z) = 36 * Nat.totient z := by
  have step3 : Nat.totient (36 * z) = 3 * Nat.totient (12 * z) := by
    have h : (36 : ℕ) * z = 3 * (12 * z) := by ring
    rw [h, Nat.totient_mul_of_prime_of_dvd (by norm_num)
      (Dvd.dvd.mul_left h3 12)]
  rw [step3, totient_12_mul h2 h3]; ring

/-- Forward transformation: if `x = d * z`, `q = d + 1` is prime,
`q ∤ z` and `φ (d * z) = d * φ z`, then `y = q * z` is a totient
duplicate of `x`. -/
lemma forward {x q d z : ℕ} (hq : q.Prime) (hdq : d + 1 = q)
    (hx : x = d * z) (hz : 0 < z) (hqz : ¬ q ∣ z)
    (hphi : Nat.totient (d * z) = d * Nat.totient z) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  refine ⟨q * z, Nat.mul_pos hq.pos hz, ?_, ?_⟩
  · rw [hx]
    intro h
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0] at hdq
        simp at hdq
        rw [← hdq] at hq
        exact absurd hq (by norm_num)
      · exact h0
    nlinarith [h, hz, hdpos]
  · have hy : Nat.totient (q * z) = (q - 1) * Nat.totient z :=
      Nat.totient_mul_of_prime_of_not_dvd hq hqz
    rw [hy, hx, hphi, show q - 1 = d by omega]

/-- Reverse transformation: if `x = q * z`, `q = d + 1` is prime,
`q ∤ z` and `φ (d * z) = d * φ z`, then `y = d * z` is a totient
duplicate of `x`. -/
lemma reverse {x q d z : ℕ} (hq : q.Prime) (hdq : d + 1 = q)
    (hx : x = q * z) (hz : 0 < z) (hqz : ¬ q ∣ z)
    (hphi : Nat.totient (d * z) = d * Nat.totient z) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hdq
      simp at hdq
      rw [← hdq] at hq
      exact absurd hq (by norm_num)
    · exact h0
  refine ⟨d * z, by positivity, ?_, ?_⟩
  · rw [hx]
    intro h
    nlinarith [h, hz, hdpos]
  · have hxphi : Nat.totient x = (q - 1) * Nat.totient z := by
      rw [hx]
      exact Nat.totient_mul_of_prime_of_not_dvd hq hqz
    rw [hphi, hxphi, show q - 1 = d by omega]

/-- The hypotheses `1806 ^ 2 ∣ x` and `8 ∣ x` give
`x = 6523272 * u` for some positive `u`
(`6523272 = 2 * 1806 ^ 2`). -/
lemma decompose {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) : ∃ u : ℕ, 0 < u ∧ x = 6523272 * u := by
  obtain ⟨t, ht⟩ := h1806
  have ht2 : 2 ∣ t := by
    obtain ⟨w, hw⟩ := h8
    have heq : 3261636 * t = 8 * w := by
      have h' : 1806 ^ 2 * t = 8 * w := ht.symm.trans hw
      norm_num at h'
      exact h'
    have h : 815409 * t = 2 * w := by
      have h4 : 4 * (815409 * t) = 4 * (2 * w) := by
        linear_combination heq
      exact Nat.mul_left_cancel (by norm_num) h4
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_two_left.mpr ⟨407704, by norm_num⟩) ⟨w, h⟩
  obtain ⟨u, hu⟩ := ht2
  refine ⟨u, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hu
      rw [hu, mul_zero] at ht
      rw [ht] at hx
      exact absurd hx (by norm_num)
    · exact h0
  · rw [ht, hu]; ring

/-- Forward criterion for each of the five primes: if `q ∈
{5, 13, 29, 173, 3613}` does not divide `x`, the conclusion
holds.  Packaged as one statement per prime via the
decomposition `x = 6523272 * u`. -/
theorem criterion_5 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h5 : ¬ 5 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
  have hz : (0 : ℕ) < 1630818 * u := by positivity
  have hqz : ¬ 5 ∣ 1630818 * u := by
    intro h
    apply h5
    rw [hxu]
    have h' := Dvd.dvd.mul_left h 4
    rwa [show 4 * (1630818 * u) = 6523272 * u by ring] at h'
  exact forward (q := 5) (d := 4) (by norm_num) (by norm_num)
    (by rw [hxu]; ring) hz hqz
    (totient_4_mul ⟨815409 * u, by ring⟩)

theorem criterion_13 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h13 : ¬ 13 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
  have hz : (0 : ℕ) < 543606 * u := by positivity
  have hqz : ¬ 13 ∣ 543606 * u := by
    intro h
    apply h13
    rw [hxu]
    have h' := Dvd.dvd.mul_left h 12
    rwa [show 12 * (543606 * u) = 6523272 * u by ring] at h'
  exact forward (q := 13) (d := 12) (by norm_num) (by norm_num)
    (by rw [hxu]; ring) hz hqz
    (totient_12_mul ⟨271803 * u, by ring⟩ ⟨181202 * u, by ring⟩)

theorem criterion_29 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h29 : ¬ 29 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
  have hz : (0 : ℕ) < 232974 * u := by positivity
  have hqz : ¬ 29 ∣ 232974 * u := by
    intro h
    apply h29
    rw [hxu]
    have h' := Dvd.dvd.mul_left h 28
    rwa [show 28 * (232974 * u) = 6523272 * u by ring] at h'
  exact forward (q := 29) (d := 28) (by norm_num) (by norm_num)
    (by rw [hxu]; ring) hz hqz
    (totient_28_mul ⟨116487 * u, by ring⟩ ⟨33282 * u, by ring⟩)

theorem criterion_173 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h173 : ¬ 173 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
  have hz : (0 : ℕ) < 37926 * u := by positivity
  have hqz : ¬ 173 ∣ 37926 * u := by
    intro h
    apply h173
    rw [hxu]
    have h' := Dvd.dvd.mul_left h 172
    rwa [show 172 * (37926 * u) = 6523272 * u by ring] at h'
  exact forward (q := 173) (d := 172) (by norm_num) (by norm_num)
    (by rw [hxu]; ring) hz hqz
    (totient_172_mul ⟨18963 * u, by ring⟩ ⟨882 * u, by ring⟩)

theorem criterion_3613 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h3613 : ¬ 3613 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
  have hz : (0 : ℕ) < 1806 * u := by positivity
  have hqz : ¬ 3613 ∣ 1806 * u := by
    intro h
    apply h3613
    rw [hxu]
    have h' := Dvd.dvd.mul_left h 3612
    rwa [show 3612 * (1806 * u) = 6523272 * u by ring] at h'
  exact forward (q := 3613) (d := 3612) (by norm_num) (by norm_num)
    (by rw [hxu]; ring) hz hqz
    (totient_3612_mul ⟨903 * u, by ring⟩ ⟨602 * u, by ring⟩
      ⟨258 * u, by ring⟩ ⟨42 * u, by ring⟩)

/-- The conclusion whenever at least one of `5, 13, 29, 173,
3613` does not divide `x`.  Explicitly non-progress: the case
where all five divide `x` is untouched. -/
theorem criterion_five {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x)
    (h : ¬ (5 ∣ x ∧ 13 ∣ x ∧ 29 ∣ x ∧ 173 ∣ x ∧ 3613 ∣ x)) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases h5 : 5 ∣ x
  · by_cases h13 : 13 ∣ x
    · by_cases h29 : 29 ∣ x
      · by_cases h173 : 173 ∣ x
        · by_cases h3613 : 3613 ∣ x
          · exact absurd ⟨h5, h13, h29, h173, h3613⟩ h
          · exact criterion_3613 hx h1806 h8 h3613
        · exact criterion_173 hx h1806 h8 h173
      · exact criterion_29 hx h1806 h8 h29
    · exact criterion_13 hx h1806 h8 h13
  · exact criterion_5 hx h1806 h8 h5

/-- Necessary condition in the remaining case: if all five
primes divide `x`, then by the stated hypothesis their squares
divide `x` (each `q - 1` divides `1806 ^ 2`, so every prime
divisor of `q - 1` divides `1806`). -/
theorem necessary_five_sq {x : ℕ}
    (hcond : ∀ q : ℕ, q.Prime →
      (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) →
      q ∣ x → q ^ 2 ∣ x)
    (h5 : 5 ∣ x) (h13 : 13 ∣ x) (h29 : 29 ∣ x) (h173 : 173 ∣ x)
    (h3613 : 3613 ∣ x) :
    5 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧
      3613 ^ 2 ∣ x := by
  have key : ∀ q : ℕ, q.Prime → q - 1 ∣ 1806 ^ 2 → q ∣ x →
      q ^ 2 ∣ x := by
    intro q hq hdvd hqx
    apply hcond q hq _ hqx
    intro p hp hpdvd
    exact hp.dvd_of_dvd_pow (dvd_trans hpdvd hdvd)
  exact ⟨key 5 (by norm_num) (by norm_num) h5,
    key 13 (by norm_num) (by norm_num) h13,
    key 29 (by norm_num) (by norm_num) h29,
    key 173 (by norm_num) (by norm_num) h173,
    key 3613 (by norm_num) (by norm_num) h3613⟩

/-- Under the extra hypothesis `27 ∣ x`, the conclusion
whenever `¬ 37 ^ 2 ∣ x`, by the `37`/`36` transformation. -/
theorem criterion_37_reverse {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x)
    (h27 : 27 ∣ x) (h37 : ¬ 37 ^ 2 ∣ x) (h : 37 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
    obtain ⟨z, hz⟩ := h
    have hzpos : 0 < z := Nat.pos_of_ne_zero (fun h0 => by omega)
    have h37z : ¬ 37 ∣ z := by
      intro hdvd
      obtain ⟨w, hw⟩ := hdvd
      apply h37
      use w
      rw [hz, hw]; ring
    have h27z : 27 ∣ z := by
      rw [hz] at h27
      exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h27
    have h8z : 8 ∣ z := by
      rw [hz] at h8
      exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h8
    exact reverse (q := 37) (d := 36) (by norm_num) (by norm_num) hz hzpos h37z
      (totient_36_mul (dvd_trans (by norm_num) h8z)
        (dvd_trans (by norm_num) h27z))
theorem criterion_37_forward {x : ℕ} (hx : 0 < x)
    (h1806 : 1806 ^ 2 ∣ x) (h8 : 8 ∣ x) (h27 : 27 ∣ x)
    (h : ¬ 37 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
    obtain ⟨u, hu, hxu⟩ := decompose hx h1806 h8
    have h3u : 3 ∣ u := by
      have h27' : 27 ∣ 6523272 * u := by
        rwa [hxu] at h27
      have h3 : 3 ∣ 724808 * u := by
        obtain ⟨w, hw⟩ := h27'
        refine ⟨w, ?_⟩
        have h9 : 9 * (724808 * u) = 9 * (3 * w) := by
          linear_combination hw
        exact Nat.mul_left_cancel (by norm_num) h9
      exact Nat.Coprime.dvd_of_dvd_mul_left
        ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
          (by norm_num)) h3
    obtain ⟨v, hv⟩ := h3u
    have hz : (0 : ℕ) < 181202 * u := by positivity
    have hqz : ¬ 37 ∣ 181202 * u := by
      intro hdvd
      apply h
      rw [hxu]
      have h' := Dvd.dvd.mul_left hdvd 36
      rwa [show 36 * (181202 * u) = 6523272 * u by ring] at h'
    exact forward (q := 37) (d := 36) (by norm_num) (by norm_num)
      (by rw [hxu]; ring) hz hqz
      (totient_36_mul ⟨90601 * u, by ring⟩
        ⟨181202 * v, by rw [hv]; ring⟩)

theorem criterion_37 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x)
    (h8 : 8 ∣ x) (h27 : 27 ∣ x) (h37 : ¬ 37 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases h : 37 ∣ x
  · exact criterion_37_reverse hx h8 h27 h37 h
  · exact criterion_37_forward hx h1806 h8 h27 h

/-- Necessary conditions on any witness. -/
theorem necessary_of_witness {x y : ℕ} (hx : 1 < x)
    (_hy : 0 < y) (_hphiy : y.totient = x.totient) (hyx : y ≠ x) :
    0 < x.totient ∧ x.totient < x ∧ (y < x ∨ x < y) := by
  have hlt : Nat.totient x < x := Nat.totient_lt x hx
  have hpos : 0 < Nat.totient x := Nat.totient_pos.mpr (by omega)
  exact ⟨hpos, hlt, by omega⟩

/-- The H1 statement with the extra hypothesis that not all of
`5, 13, 29, 173, 3613` divide `x`.  Explicitly non-progress:
the remaining case is untouched. -/
theorem h1_subcase :
    ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ 16 ∣ x →
      (∀ q : ℕ, q.Prime →
        (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) →
        q ∣ x → q ^ 2 ∣ x) →
      ¬ (5 ∣ x ∧ 13 ∣ x ∧ 29 ∣ x ∧ 173 ∣ x ∧ 3613 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient :=
  fun _ hx h1806 h8 _ _ h => criterion_five hx h1806 h8 h

end A007374

#print axioms A007374.totient_3612_mul
#print axioms A007374.criterion_five
#print axioms A007374.necessary_five_sq
#print axioms A007374.criterion_37
#print axioms A007374.necessary_of_witness
#print axioms A007374.h1_subcase
