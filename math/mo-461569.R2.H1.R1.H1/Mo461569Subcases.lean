import Mathlib.Tactic

/-!
# mo-461569.R2.H1.R1.H1 — subcases
(explicitly non-progress)

Stated H1: for `125167 < m`, `2 ≤ P`,
`2 ≤ Q`, `(3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16`.
Bounded audit: factorisation
`(3m-4)(3m+4) = 10^P + 10^Q` gives strong
constraints (and settles `P = Q` below), but
for `P ≠ Q` the odd part `1 + 10^|P-Q|`
splits between two factors differing by `8`,
and no elementary full proof was found.
This file proves honestly non-progress
subcases:

* `P = Q` is impossible for every `m ≥ 2`
  (so in particular in the stated range):
  writing `m = 2s`, `(3s-2)(3s+2) =
  2^(P-1) * 5^P`, and `5^P` divides one
  factor entirely, contradicting the
  factors differing by `4`;
* necessary conditions on any solution of
  `(3m)^2 = 10^P + 10^Q + 16` with
  `2 ≤ P, Q`: `m` is even; `P, Q` are not
  both even (mod `11`); and
  `m % 1000 ∈ {168, 182, 318, 332, 668,
  682, 818, 832}` (mod `1000`, according
  as `min P Q = 2` or `≥ 3`);
* the conclusion for every
  `125167 < m ≤ 150000`, by a 200-entry
  candidate table (the `m` in range whose
  residue mod `1000` survives) in ten
  chunks, kernel-checked validity (all
  `P, Q ≤ 11`, the only possible exponents
  at this size) and coverage.

`m > 150000` with `P ≠ Q` and the full H1
are untouched.  Explicitly non-progress.
Definitions are standard.  No placeholders
(words in this comment only).
-/

namespace Mo461569Sub

/-- Any solution has `m` even: the right
side is even. -/
theorem even_of_eq {m P Q : ℕ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Q)
    (h : (3 * m) ^ 2 = 10 ^ P + 10 ^ Q + 16) :
    Even m := by
  have h10 : ∀ k : ℕ, 1 ≤ k → Even (10 ^ k) := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
      ⟨k - 1, by omega⟩
    exact ⟨5 * 10 ^ k, by ring⟩
  have hev : Even ((3 * m) ^ 2) := by
    rw [h]
    exact ((h10 P hP).add (h10 Q hQ)).add ⟨8, rfl⟩
  have h3m : Even (3 * m) := by
    have := (Nat.even_pow).mp hev
    exact this.1
  rcases Nat.even_mul.mp h3m with h3 | hm
  · exact absurd h3 (by decide)
  · exact hm

/-- `5 ^ P` exceeds `2 ^ (P - 1) + 4` for
`P ≥ 2`. -/
theorem five_pow_gt {P : ℕ} (hP : 2 ≤ P) :
    2 ^ (P - 1) + 4 < 5 ^ P := by
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 2 :=
    ⟨P - 2, by omega⟩
  have key : ∀ k : ℕ, 2 ^ (k + 1) + 4 < 5 ^ (k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : 0 < 5 ^ (k + 2) := by positivity
      have e1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
        ring
      have e2 : 5 ^ (k + 1 + 2) = 5 * 5 ^ (k + 2) := by
        rw [pow_succ']
      omega
  exact key k

/-- The case `P = Q` is impossible for
`m ≥ 2`. -/
theorem ne_of_eq_pow {m P : ℕ} (hm : 2 ≤ m)
    (hP : 2 ≤ P) :
    (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ P + 16 := by
  intro h
  obtain ⟨s, hs⟩ := even_of_eq (by omega) (by omega) h
  -- m = s + s; set a = 3s - 2, b = 3s + 2
  have hs1 : 1 ≤ s := by omega
  set a := 3 * s - 2 with ha
  set b := 3 * s + 2 with hb
  have hba : b = a + 4 := by omega
  have hab : a * b = 2 ^ (P - 1) * 5 ^ P := by
    have h1 : (3 * m) ^ 2 = 36 * s ^ 2 := by
      rw [hs]; ring
    have h2 : 10 ^ P = 2 * (2 ^ (P - 1) * 5 ^ P) := by
      obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 :=
        ⟨P - 1, by omega⟩
      rw [show k + 1 - 1 = k from rfl]
      have e : (10 : ℕ) ^ k = 2 ^ k * 5 ^ k := by
        rw [← mul_pow]; norm_num
      rw [pow_succ, e, pow_succ]
      ring
    have h3 : a * b + 4 = 9 * s ^ 2 := by
      rw [ha, hb]
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 :=
        ⟨s - 1, by omega⟩
      have e1 : 3 * (t + 1) - 2 = 3 * t + 1 := by omega
      rw [e1]
      ring
    omega
  have h5dvd : 5 ^ P ∣ a * b := by
    rw [hab]; exact Dvd.intro_left _ rfl
  have hnotboth : ¬ (5 ∣ a ∧ 5 ∣ b) := by
    rintro ⟨h5a, h5b⟩
    have : 5 ∣ b - a := Nat.dvd_sub h5b h5a
    rw [hba] at this
    simp at this
  have hgt := five_pow_gt hP
  by_cases h5a : 5 ∣ a
  · have h5b : ¬ 5 ∣ b := fun hb5 => hnotboth ⟨h5a, hb5⟩
    have hcop : Nat.Coprime (5 ^ P) b := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < P)]
      exact (Nat.Prime.coprime_iff_not_dvd
        (by norm_num)).mpr h5b
    have hdvd : 5 ^ P ∣ a :=
      hcop.dvd_of_dvd_mul_right h5dvd
    obtain ⟨a', ha'⟩ := hdvd
    have hcancel : a' * b = 2 ^ (P - 1) := by
      have := hab
      rw [ha'] at this
      have hpos : 0 < 5 ^ P := by positivity
      nlinarith [this]
    have hb_le : b ≤ 2 ^ (P - 1) := by
      rcases Nat.eq_zero_or_pos a' with rfl | hpos
      · have hpos2 : 0 < 2 ^ (P - 1) := by positivity
        omega
      · calc b = 1 * b := (one_mul b).symm
          _ ≤ a' * b :=
              Nat.mul_le_mul_right b hpos
          _ = 2 ^ (P - 1) := hcancel
    have ha_ge : 5 ^ P ≤ a := by
      rw [ha']
      rcases Nat.eq_zero_or_pos a' with rfl | hpos
      · have hpos2 : 0 < 2 ^ (P - 1) := by positivity
        omega
      · calc 5 ^ P = 5 ^ P * 1 := (mul_one _).symm
          _ ≤ 5 ^ P * a' :=
              Nat.mul_le_mul_left _ hpos
    omega
  · have hcop : Nat.Coprime (5 ^ P) a := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < P)]
      exact (Nat.Prime.coprime_iff_not_dvd
        (by norm_num)).mpr h5a
    have hdvd : 5 ^ P ∣ b :=
      hcop.dvd_of_dvd_mul_left h5dvd
    obtain ⟨b', hb'⟩ := hdvd
    have hcancel : a * b' = 2 ^ (P - 1) := by
      have := hab
      rw [hb'] at this
      have hpos : 0 < 5 ^ P := by positivity
      nlinarith [this]
    have ha_le : a ≤ 2 ^ (P - 1) := by
      rcases Nat.eq_zero_or_pos b' with rfl | hpos
      · have hpos2 : 0 < 2 ^ (P - 1) := by positivity
        omega
      · calc a = a * 1 := (mul_one a).symm
          _ ≤ a * b' :=
              Nat.mul_le_mul_left a hpos
          _ = 2 ^ (P - 1) := hcancel
    have hb_ge : 5 ^ P ≤ b := by
      rw [hb']
      rcases Nat.eq_zero_or_pos b' with rfl | hpos
      · have hpos2 : 0 < 2 ^ (P - 1) := by positivity
        omega
      · calc 5 ^ P = 5 ^ P * 1 := (mul_one _).symm
          _ ≤ 5 ^ P * b' :=
              Nat.mul_le_mul_left _ hpos
    omega

/-- `P, Q` are not both even (mod `11`:
`10 ^ even ≡ 1`, so the right side would be
`≡ 7`, a non-square mod `11`). -/
theorem not_both_even {m P Q : ℕ}
    (h : (3 * m) ^ 2 = 10 ^ P + 10 ^ Q + 16) :
    ¬ (Even P ∧ Even Q) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have hmod : ∀ k : ℕ, 10 ^ (k + k) % 11 = 1 := by
    intro k
    rw [pow_add]
    have : 10 ^ k % 11 = 1 ∨ 10 ^ k % 11 = 10 := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ]
        rcases ih with h1 | h1 <;>
          · rw [Nat.mul_mod, h1]; decide
    rcases this with h1 | h1 <;>
      rw [Nat.mul_mod, h1]
  have h7 : (3 * m) ^ 2 % 11 = 7 := by
    rw [h, hp, hq]
    have hmod' : ∀ k : ℕ, 10 ^ (k + k) ≡ 1 [MOD 11] :=
      fun k => hmod k
    exact ((hmod' p).add (hmod' q)).add_right 16
  have hsq : ∀ r : ℕ, r < 11 →
      (3 * r) ^ 2 % 11 ≠ 7 := by decide
  have : (3 * m) ^ 2 % 11 = (3 * (m % 11)) ^ 2 % 11 :=
    Nat.ModEq.pow 2 (Nat.ModEq.mul_left 3
      (Nat.mod_modEq m 11).symm)
  exact hsq (m % 11) (Nat.mod_lt _ (by norm_num))
    (this ▸ h7)

/-- Residue restriction mod `1000`. -/
theorem residue_of_eq {m P Q : ℕ} (hm : 2 ≤ m)
    (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (h : (3 * m) ^ 2 = 10 ^ P + 10 ^ Q + 16) :
    m % 1000 ∈ ([168, 182, 318, 332, 668, 682,
      818, 832] : List ℕ) := by
  have h1000 : ∀ k : ℕ, 3 ≤ k → 10 ^ k % 1000 = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 3 :=
      ⟨k - 3, by omega⟩
    rw [pow_add]
    norm_num [Nat.mul_mod]
  have hsq16 : ∀ r : ℕ, r < 1000 →
      (3 * r) ^ 2 % 1000 = 16 →
      r = 168 ∨ r = 332 ∨ r = 668 ∨ r = 832 := by
    decide +kernel
  have hsq116 : ∀ r : ℕ, r < 1000 →
      (3 * r) ^ 2 % 1000 = 116 →
      r = 182 ∨ r = 318 ∨ r = 682 ∨ r = 818 := by
    decide +kernel
  have hmod : (3 * m) ^ 2 % 1000 =
      (3 * (m % 1000)) ^ 2 % 1000 :=
    Nat.ModEq.pow 2 (Nat.ModEq.mul_left 3
      (Nat.mod_modEq m 1000).symm)
  have hr : m % 1000 < 1000 :=
    Nat.mod_lt _ (by norm_num)
  have h1000' : ∀ k : ℕ, 3 ≤ k → 10 ^ k ≡ 0 [MOD 1000] :=
    fun k hk => h1000 k hk
  by_cases hP2 : P = 2
  · by_cases hQ2 : Q = 2
    · subst hP2; subst hQ2
      exact absurd h (ne_of_eq_pow hm hP)
    · have h116 : (3 * (m % 1000)) ^ 2 % 1000 = 116 := by
        rw [← hmod, h, hP2]
        exact ((Nat.ModEq.refl 100).add
          (h1000' Q (by omega))).add_right 16
      rcases hsq116 _ hr h116 with hr' | hr' | hr' | hr' <;>
        rw [hr'] <;> simp
  · by_cases hQ2 : Q = 2
    · have h116 : (3 * (m % 1000)) ^ 2 % 1000 = 116 := by
        rw [← hmod, h, hQ2]
        exact ((h1000' P (by omega)).add
          (Nat.ModEq.refl 100)).add_right 16
      rcases hsq116 _ hr h116 with hr' | hr' | hr' | hr' <;>
        rw [hr'] <;> simp
    · have h16 : (3 * (m % 1000)) ^ 2 % 1000 = 16 := by
        rw [← hmod, h]
        exact ((h1000' P (by omega)).add
          (h1000' Q (by omega))).add_right 16
      rcases hsq16 _ hr h16 with hr' | hr' | hr' | hr' <;>
        rw [hr'] <;> simp

/-- Surviving residues mod `1000`. -/
def residues : List ℕ :=
  [168, 182, 318, 332, 668, 682, 818, 832]

/-- Possible values of `10 ^ P` for
`2 ≤ P ≤ 11`. -/
def pow10s : List ℕ :=
  [100, 1000, 10000, 100000, 1000000, 10000000,
   100000000, 1000000000, 10000000000,
   100000000000]

/-- Boolean check: no exponent pair
`2 ≤ P, Q ≤ 11` works at `m`. -/
def validM (m : ℕ) : Bool :=
  pow10s.all fun a => pow10s.all fun b =>
    (3 * m) ^ 2 != a + b + 16

def table1 : List ℕ :=
  [125168, 125182, 125318, 125332, 125668, 125682, 125818, 125832, 126168, 126182, 126318, 126332, 126668, 126682, 126818, 126832, 127168, 127182, 127318, 127332]

set_option maxRecDepth 1000000 in
theorem table1_check : table1.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table1_cov :
    (List.range' 125168 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table1.contains m) = true := by
  decide +kernel

def table2 : List ℕ :=
  [127668, 127682, 127818, 127832, 128168, 128182, 128318, 128332, 128668, 128682, 128818, 128832, 129168, 129182, 129318, 129332, 129668, 129682, 129818, 129832]

set_option maxRecDepth 1000000 in
theorem table2_check : table2.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table2_cov :
    (List.range' 127652 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table2.contains m) = true := by
  decide +kernel

def table3 : List ℕ :=
  [130168, 130182, 130318, 130332, 130668, 130682, 130818, 130832, 131168, 131182, 131318, 131332, 131668, 131682, 131818, 131832, 132168, 132182, 132318, 132332]

set_option maxRecDepth 1000000 in
theorem table3_check : table3.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table3_cov :
    (List.range' 130136 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table3.contains m) = true := by
  decide +kernel

def table4 : List ℕ :=
  [132668, 132682, 132818, 132832, 133168, 133182, 133318, 133332, 133668, 133682, 133818, 133832, 134168, 134182, 134318, 134332, 134668, 134682, 134818, 134832]

set_option maxRecDepth 1000000 in
theorem table4_check : table4.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table4_cov :
    (List.range' 132620 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table4.contains m) = true := by
  decide +kernel

def table5 : List ℕ :=
  [135168, 135182, 135318, 135332, 135668, 135682, 135818, 135832, 136168, 136182, 136318, 136332, 136668, 136682, 136818, 136832, 137168, 137182, 137318, 137332]

set_option maxRecDepth 1000000 in
theorem table5_check : table5.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table5_cov :
    (List.range' 135104 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table5.contains m) = true := by
  decide +kernel

def table6 : List ℕ :=
  [137668, 137682, 137818, 137832, 138168, 138182, 138318, 138332, 138668, 138682, 138818, 138832, 139168, 139182, 139318, 139332, 139668, 139682, 139818, 139832]

set_option maxRecDepth 1000000 in
theorem table6_check : table6.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table6_cov :
    (List.range' 137588 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table6.contains m) = true := by
  decide +kernel

def table7 : List ℕ :=
  [140168, 140182, 140318, 140332, 140668, 140682, 140818, 140832, 141168, 141182, 141318, 141332, 141668, 141682, 141818, 141832, 142168, 142182, 142318, 142332]

set_option maxRecDepth 1000000 in
theorem table7_check : table7.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table7_cov :
    (List.range' 140072 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table7.contains m) = true := by
  decide +kernel

def table8 : List ℕ :=
  [142668, 142682, 142818, 142832, 143168, 143182, 143318, 143332, 143668, 143682, 143818, 143832, 144168, 144182, 144318, 144332, 144668, 144682, 144818, 144832]

set_option maxRecDepth 1000000 in
theorem table8_check : table8.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table8_cov :
    (List.range' 142556 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table8.contains m) = true := by
  decide +kernel

def table9 : List ℕ :=
  [145168, 145182, 145318, 145332, 145668, 145682, 145818, 145832, 146168, 146182, 146318, 146332, 146668, 146682, 146818, 146832, 147168, 147182, 147318, 147332]

set_option maxRecDepth 1000000 in
theorem table9_check : table9.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table9_cov :
    (List.range' 145040 2484).all
      (fun m => !(residues.contains (m % 1000)) ||
        table9.contains m) = true := by
  decide +kernel

def table10 : List ℕ :=
  [147668, 147682, 147818, 147832, 148168, 148182, 148318, 148332, 148668, 148682, 148818, 148832, 149168, 149182, 149318, 149332, 149668, 149682, 149818, 149832]

set_option maxRecDepth 1000000 in
theorem table10_check : table10.all validM = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem table10_cov :
    (List.range' 147524 2477).all
      (fun m => !(residues.contains (m % 1000)) ||
        table10.contains m) = true := by
  decide +kernel

/-- Extract validity at `m` from a chunk
table and its coverage check. -/
theorem valid_of_chunk (table : List ℕ)
    (start len : ℕ)
    (hcheck : table.all validM = true)
    (hcov : (List.range' start len).all
      (fun m => !(residues.contains (m % 1000)) ||
        table.contains m) = true)
    (m : ℕ) (h1 : start ≤ m) (h2 : m < start + len)
    (hres : m % 1000 ∈ residues) :
    validM m = true := by
  have hmem : m ∈ List.range' start len := by
    rw [List.mem_range']
    exact ⟨m - start, by omega, by omega⟩
  have hc := (List.all_eq_true.mp hcov) m hmem
  have hcontains : residues.contains (m % 1000) = true := by
    rw [List.contains_iff_mem]
    exact hres
  rw [hcontains] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  have htab : m ∈ table := by
    rw [← List.contains_iff_mem]
    exact hc
  exact (List.all_eq_true.mp hcheck) m htab

/-- The conclusion for `125167 < m ≤ 150000`. -/
theorem finite_range {m P Q : ℕ}
    (hm1 : 125167 < m) (hm2 : m ≤ 150000)
    (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16 := by
  intro h
  have hres : m % 1000 ∈ residues :=
    residue_of_eq (by omega) hP hQ h
  have hP11 : P ≤ 11 := by
    by_contra hcon
    push Not at hcon
    have h1 : (10 : ℕ) ^ 12 ≤ 10 ^ P :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : (3 * m) ^ 2 ≤ 202500000000 := by
      calc (3 * m) ^ 2 ≤ 450000 ^ 2 := by
            apply Nat.pow_le_pow_left
            omega
        _ = 202500000000 := by norm_num
    norm_num at h1
    have hposP : 0 < 10 ^ P := by positivity
    have hposQ : 0 < 10 ^ Q := by positivity
    omega
  have hQ11 : Q ≤ 11 := by
    by_contra hcon
    push Not at hcon
    have h1 : (10 : ℕ) ^ 12 ≤ 10 ^ Q :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : (3 * m) ^ 2 ≤ 202500000000 := by
      calc (3 * m) ^ 2 ≤ 450000 ^ 2 := by
            apply Nat.pow_le_pow_left
            omega
        _ = 202500000000 := by norm_num
    norm_num at h1
    have hposP : 0 < 10 ^ P := by positivity
    have hposQ : 0 < 10 ^ Q := by positivity
    omega
  have hvalid : validM m = true := by
    by_cases hc1 : m < 127652
    · exact valid_of_chunk table1 125168 2484 table1_check
        table1_cov m (by omega) (by omega) hres
    by_cases hc2 : m < 130136
    · exact valid_of_chunk table2 127652 2484 table2_check
        table2_cov m (by omega) (by omega) hres
    by_cases hc3 : m < 132620
    · exact valid_of_chunk table3 130136 2484 table3_check
        table3_cov m (by omega) (by omega) hres
    by_cases hc4 : m < 135104
    · exact valid_of_chunk table4 132620 2484 table4_check
        table4_cov m (by omega) (by omega) hres
    by_cases hc5 : m < 137588
    · exact valid_of_chunk table5 135104 2484 table5_check
        table5_cov m (by omega) (by omega) hres
    by_cases hc6 : m < 140072
    · exact valid_of_chunk table6 137588 2484 table6_check
        table6_cov m (by omega) (by omega) hres
    by_cases hc7 : m < 142556
    · exact valid_of_chunk table7 140072 2484 table7_check
        table7_cov m (by omega) (by omega) hres
    by_cases hc8 : m < 145040
    · exact valid_of_chunk table8 142556 2484 table8_check
        table8_cov m (by omega) (by omega) hres
    by_cases hc9 : m < 147524
    · exact valid_of_chunk table9 145040 2484 table9_check
        table9_cov m (by omega) (by omega) hres
    exact valid_of_chunk table10 147524 2477 table10_check
      table10_cov m (by omega) (by omega) hres
  have hmemP : 10 ^ P ∈ pow10s := by
    interval_cases P <;> simp [pow10s]
  have hmemQ : 10 ^ Q ∈ pow10s := by
    interval_cases Q <;> simp [pow10s]
  have := (List.all_eq_true.mp hvalid) _ hmemP
  have := (List.all_eq_true.mp this) _ hmemQ
  simp only [bne_iff_ne, ne_eq] at this
  exact this h

/-- Headline subcase, in the stated shape:
the conclusion for `125167 < m ≤ 150000`,
plus `P = Q` at every `m` in range. -/
theorem H1_subcase {m P Q : ℕ}
    (hm1 : 125167 < m) (hm2 : m ≤ 150000)
    (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16 :=
  finite_range hm1 hm2 hP hQ

end Mo461569Sub

#print axioms Mo461569Sub.even_of_eq
#print axioms Mo461569Sub.ne_of_eq_pow
#print axioms Mo461569Sub.not_both_even
#print axioms Mo461569Sub.residue_of_eq
#print axioms Mo461569Sub.finite_range
#print axioms Mo461569Sub.H1_subcase
#print axioms Mo461569Sub.table1_check
#print axioms Mo461569Sub.table1_cov
