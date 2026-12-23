import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# oeis-a228424.R1.H1 — full proof

Stated H1: for naturals `k p` and integers
`u v`, if
`8p + 1 = 9^k * ((12u+1)^2 + 8(3v)^2)`,
then there are at least `k+1` distinct
naturals `x` with `p = x(x+1)/2 + y^2` for
some `y`.

Proof in `ℤ[√-2]`: put
`α = (12u+1) + 6v√-2` and `π = 1 + √-2`.
For `j = 0, …, k`, the elements
`β_j = π^j π̄^(2k-j) α` all have norm
`8p+1`, odd real part and even imaginary
part, so `β_j = ±(2x_j+1) + 2y_j√-2` gives
`p = x_j(x_j+1)/2 + y_j^2`.  The `x_j` are
distinct: equality would force
`β_i = ±β_j` or `±β̄_j` for `i < j ≤ k`,
but `β_i` has exact `π`-adic valuation `i`
(since `α ≡ 1` modulo `π`, as
`(12u+1) - 6v ≡ 1 [MOD 3]`) while
`β_j` and `β̄_j` are divisible by
`π^(i+1)`.
No `sorry`/`admit`/`native_decide` (words in
this comment only).
-/

namespace A228424H1

open Zsqrtd

abbrev R := Zsqrtd (-2)

def pi : R := ⟨1, 1⟩

def pibar : R := ⟨1, -1⟩

def conj (z : R) : R := ⟨z.re, -z.im⟩

def beta (k : ℕ) (α : R) (j : ℕ) : R :=
  pi ^ j * pibar ^ (2 * k - j) * α

lemma re_mul (z w : R) :
    (z * w).re = z.re * w.re - 2 * z.im * w.im := by
  simp; ring

lemma im_mul (z w : R) :
    (z * w).im = z.re * w.im + z.im * w.re := by
  simp

lemma norm_eq (z : R) :
    z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm]; ring

lemma norm_pi : pi.norm = 3 := by
  simp [pi, norm_eq]

lemma norm_pibar : pibar.norm = 3 := by
  simp [pibar, norm_eq]

lemma norm_pow (z : R) (m : ℕ) :
    (z ^ m).norm = z.norm ^ m := by
  induction m with
  | zero => simp [norm_eq]
  | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- The map `a + b√-2 ↦ a - b` modulo `3`,
i.e. reduction modulo `π = 1 + √-2`. -/
def phi (z : R) : ZMod 3 := (z.re : ZMod 3) - z.im

lemma phi_mul (z w : R) : phi (z * w) = phi z * phi w := by
  simp only [phi, re_mul, im_mul]
  push_cast
  ring_nf
  rw [show (2 : ZMod 3) = -1 by decide]
  ring

lemma phi_pi : phi pi = 0 := by
  simp [phi, pi]

lemma phi_pibar : phi pibar = 2 := by
  simp [phi, pibar]
  decide

lemma phi_pow_pibar (m : ℕ) : phi (pibar ^ m) = 2 ^ m := by
  induction m with
  | zero => simp [phi]
  | succ m ih =>
    rw [pow_succ, phi_mul, ih, phi_pibar, pow_succ]

lemma not_dvd_pi {α : R} (hα : phi α = 1) (m : ℕ) :
    ¬ pi ∣ pibar ^ m * α := by
  rintro ⟨δ, hδ⟩
  have h1 : phi (pibar ^ m * α) = 2 ^ m := by
    rw [phi_mul, phi_pow_pibar, hα, mul_one]
  have h2 : phi (pibar ^ m * α) = 0 := by
    rw [hδ, phi_mul, phi_pi, zero_mul]
  rw [h1] at h2
  exact pow_ne_zero m (by decide : (2 : ZMod 3) ≠ 0) h2

lemma norm_eq_zero {z : R} (h : z.norm = 0) : z = 0 := by
  rw [norm_eq] at h
  have hre : z.re = 0 := by
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  ext <;> simp [hre, him]

lemma cancel_pi_pow {i : ℕ} {γ δ : R}
    (h : pi ^ i * γ = pi ^ i * δ) : γ = δ := by
  have h0 : pi ^ i * (γ - δ) = 0 := by
    rw [mul_sub, h, sub_self]
  have hn : (pi ^ i * (γ - δ)).norm = 0 := by
    rw [h0]; simp [norm_eq]
  rw [Zsqrtd.norm_mul, norm_pow, norm_pi] at hn
  have : (γ - δ).norm = 0 := by
    rcases mul_eq_zero.mp hn with h3 | h3
    · exact absurd h3 (pow_ne_zero i (by norm_num))
    · exact h3
  have := norm_eq_zero this
  exact sub_eq_zero.mp this

lemma not_dvd_pow_succ {α : R} (hα : phi α = 1)
    (k i : ℕ) :
    ¬ pi ^ (i + 1) ∣ beta k α i := by
  rintro ⟨δ, hδ⟩
  apply not_dvd_pi hα (2 * k - i)
  use δ
  apply cancel_pi_pow (i := i)
  have hb : pi ^ i * (pibar ^ (2 * k - i) * α)
      = beta k α i := by
    simp only [beta]; ring
  rw [hb, hδ, pow_succ]
  ring

lemma parity_mul {z w : R}
    (hz : Odd z.re ∧ Even z.im)
    (hw : Odd w.re ∧ Even w.im) :
    Odd (z * w).re ∧ Even (z * w).im := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hw
  constructor
  · refine ⟨2 * a * c + a + c - 4 * b * d, ?_⟩
    rw [re_mul, ha, hb, hc, hd]; ring
  · refine ⟨(2 * a + 1) * d + b * (2 * c + 1), ?_⟩
    rw [im_mul, ha, hb, hc, hd]; ring

lemma parity_pow {z : R}
    (hz : Odd z.re ∧ Even z.im) (m : ℕ) :
    Odd (z ^ m).re ∧ Even (z ^ m).im := by
  induction m with
  | zero => constructor <;> simp
  | succ m ih =>
    rw [pow_succ]
    exact parity_mul ih hz

lemma beta_parity {α : R} (hα : Odd α.re ∧ Even α.im)
    {k j : ℕ} (hj : j ≤ k) :
    Odd (beta k α j).re ∧ Even (beta k α j).im := by
  have hP : pi ^ j * pibar ^ (2 * k - j)
      = (3 : R) ^ j * (pibar ^ 2) ^ (k - j) := by
    have hpi : pi * pibar = 3 := by
      ext <;> simp [pi, pibar]
    rw [show 2 * k - j = j + 2 * (k - j) by omega,
      pow_add, pow_mul, ← mul_assoc, ← mul_pow, hpi]
  have h3 : Odd ((3 : R) ^ j).re ∧ Even ((3 : R) ^ j).im := by
    apply parity_pow
    show Odd (3 : ℤ) ∧ Even (0 : ℤ)
    exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  have h2 : Odd ((pibar ^ 2) ^ (k - j)).re
      ∧ Even ((pibar ^ 2) ^ (k - j)).im := by
    apply parity_pow
    constructor
    · refine ⟨-1, ?_⟩; simp [pibar, pow_two]
    · refine ⟨-1, ?_⟩; simp [pibar, pow_two]
  unfold beta
  rw [hP]
  exact parity_mul (parity_mul h3 h2) hα

lemma beta_norm {α : R} {k j : ℕ} (hj : j ≤ k) :
    (beta k α j).norm = 9 ^ k * α.norm := by
  simp only [beta, Zsqrtd.norm_mul, norm_pow, norm_pi,
    norm_pibar]
  have h1 : (3 : ℤ) ^ j * 3 ^ (2 * k - j) = 9 ^ k := by
    rw [← pow_add, show j + (2 * k - j) = 2 * k by omega,
      pow_mul]
    norm_num
  calc (3 : ℤ) ^ j * 3 ^ (2 * k - j) * α.norm
      = 9 ^ k * α.norm := by rw [h1]

lemma conj_mul (z w : R) :
    conj (z * w) = conj z * conj w := by
  ext
  · simp [conj]
  · simp [conj]; ring

lemma conj_pow (z : R) (m : ℕ) :
    conj (z ^ m) = (conj z) ^ m := by
  induction m with
  | zero => ext <;> simp [conj]
  | succ m ih => rw [pow_succ, conj_mul, ih, pow_succ]

lemma conj_pi : conj pi = pibar := rfl

lemma conj_pibar : conj pibar = pi := rfl

lemma conj_beta (k : ℕ) (α : R) (j : ℕ) :
    conj (beta k α j)
      = pibar ^ j * pi ^ (2 * k - j) * conj α := by
  simp only [beta, conj_mul, conj_pow, conj_pi, conj_pibar]

lemma dvd_pow_succ_beta {α : R} {k i j : ℕ}
    (h : i + 1 ≤ j) : pi ^ (i + 1) ∣ beta k α j := by
  use pi ^ (j - (i + 1)) * pibar ^ (2 * k - j) * α
  have hpow : pi ^ j = pi ^ (i + 1) * pi ^ (j - (i + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  unfold beta
  rw [hpow]
  ring

lemma dvd_pow_succ_conj_beta {α : R} {k i j : ℕ}
    (h : i + 1 ≤ 2 * k - j) :
    pi ^ (i + 1) ∣ conj (beta k α j) := by
  rw [conj_beta]
  use pibar ^ j * pi ^ (2 * k - j - (i + 1)) * conj α
  have hpow : pi ^ (2 * k - j)
      = pi ^ (i + 1) * pi ^ (2 * k - j - (i + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

lemma beta_re_natAbs_ne_of_lt {α : R}
    (hα : phi α = 1) {k i j : ℕ}
    (hij : i < j) (hj : j ≤ k) :
    (beta k α i).re.natAbs ≠ (beta k α j).re.natAbs := by
  intro hAbs
  have hnorm : (beta k α i).re ^ 2 + 2 * (beta k α i).im ^ 2
      = (beta k α j).re ^ 2 + 2 * (beta k α j).im ^ 2 := by
    rw [← norm_eq, ← norm_eq,
      beta_norm (by omega : i ≤ k), beta_norm hj]
  have hre2 : (beta k α i).re ^ 2 = (beta k α j).re ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ℤ) ^ 2) hAbs
    rwa [Int.natAbs_sq, Int.natAbs_sq] at h
  have him2 : (beta k α i).im ^ 2 = (beta k α j).im ^ 2 := by
    linarith
  have hre := sq_eq_sq_iff_eq_or_eq_neg.mp hre2
  have him := sq_eq_sq_iff_eq_or_eq_neg.mp him2
  have hdvd : pi ^ (i + 1) ∣ beta k α i := by
    rcases hre with hre | hre <;> rcases him with him | him
    · have hEq : beta k α i = beta k α j := by
        ext <;> simp [hre, him]
      rw [hEq]
      exact dvd_pow_succ_beta hij
    · have hEq : beta k α i = conj (beta k α j) := by
        ext
        · simp [conj, hre]
        · simp [conj, him]
      rw [hEq]
      exact dvd_pow_succ_conj_beta (by omega)
    · have hEq : beta k α i = -conj (beta k α j) := by
        ext
        · simp [conj, hre]
        · simp [conj, him]
      obtain ⟨δ, hδ⟩ :=
        dvd_pow_succ_conj_beta (α := α) (k := k) (i := i)
          (j := j) (by omega)
      exact ⟨-δ, by rw [hEq, hδ]; ring⟩
    · have hEq : beta k α i = -beta k α j := by
        ext <;> simp [hre, him]
      obtain ⟨δ, hδ⟩ :=
        dvd_pow_succ_beta (α := α) (k := k) (i := i)
          (j := j) hij
      exact ⟨-δ, by rw [hEq, hδ]; ring⟩
  exact not_dvd_pow_succ hα k i hdvd

theorem h1 : ∀ (k p : ℕ) (u v : ℤ),
    8 * (p : ℤ) + 1
      = 9 ^ k * ((12 * u + 1) ^ 2 + 8 * (3 * v) ^ 2) →
    ∃ s : Finset ℕ, k + 1 ≤ s.card ∧
      ∀ x ∈ s, ∃ y : ℕ, p = x * (x + 1) / 2 + y ^ 2 := by
  intro k p u v h
  set α : R := ⟨12 * u + 1, 6 * v⟩ with hαdef
  have hαphi : phi α = 1 := by
    simp only [phi, hαdef]
    push_cast
    rw [show (12 : ZMod 3) = 0 by decide,
      show (6 : ZMod 3) = 0 by decide]
    simp
  have hαpar : Odd α.re ∧ Even α.im := by
    constructor
    · exact ⟨6 * u, by show 12 * u + 1 = 2 * (6 * u) + 1; ring⟩
    · exact ⟨3 * v, by show 6 * v = 3 * v + 3 * v; ring⟩
  have hαnorm : α.norm
      = (12 * u + 1) ^ 2 + 8 * (3 * v) ^ 2 := by
    rw [norm_eq]
    show (12 * u + 1) ^ 2 + 2 * (6 * v) ^ 2 = _
    ring
  set xOf : ℕ → ℕ :=
    fun j => ((beta k α j).re.natAbs - 1) / 2 with hxOf
  have hxOf_eq : ∀ j : ℕ, j ≤ k →
      (beta k α j).re.natAbs = 2 * xOf j + 1 := by
    intro j hj
    have hodd : Odd (beta k α j).re.natAbs :=
      Odd.natAbs (beta_parity hαpar hj).1
    obtain ⟨t, ht⟩ := hodd
    show (beta k α j).re.natAbs
      = 2 * (((beta k α j).re.natAbs - 1) / 2) + 1
    omega
  refine ⟨(Finset.range (k + 1)).image xOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact beta_re_natAbs_ne_of_lt (k := k) hαphi hlt (by omega)
          (by rw [hxOf_eq a (by omega), hxOf_eq b (by omega),
            hab])
      · exact beta_re_natAbs_ne_of_lt (k := k) hαphi hlt (by omega)
          (by rw [hxOf_eq b (by omega), hxOf_eq a (by omega),
            hab])
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjk : j ≤ k := by omega
    obtain ⟨t, ht⟩ := (beta_parity hαpar hjk).2
    refine ⟨t.natAbs, ?_⟩
    have hnorm : (beta k α j).re ^ 2
        + 2 * (beta k α j).im ^ 2 = 8 * (p : ℤ) + 1 := by
      rw [← norm_eq, beta_norm hjk, hαnorm, ← h]
    have hre2 : (beta k α j).re ^ 2
        = ((2 * xOf j + 1 : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq, hxOf_eq j hjk]
    have him2 : (beta k α j).im ^ 2
        = 4 * (t.natAbs : ℤ) ^ 2 := by
      rw [ht, Int.natAbs_sq]
      ring
    have hnat : (2 * xOf j + 1) ^ 2 + 8 * t.natAbs ^ 2
        = 8 * p + 1 := by
      have hz : ((2 * xOf j + 1 : ℕ) : ℤ) ^ 2
          + 8 * (t.natAbs : ℤ) ^ 2 = 8 * (p : ℤ) + 1 := by
        linarith [hnorm, hre2, him2]
      exact_mod_cast hz
    have hexp : (2 * xOf j + 1) ^ 2
        = 4 * (xOf j * (xOf j + 1)) + 1 := by ring
    obtain ⟨w, hw⟩ := Nat.even_mul_succ_self (xOf j)
    omega

#print axioms h1


end A228424H1
