import Mathlib.Tactic

/-!
# ltf-degree1-weight-bks — non-progress subcases (entry 558)

Own explicit definitions.  The posed question — the
Benjamini–Kalai–Schramm conjecture that every linear threshold
function has Fourier weight `W^{≤1} ≥ 2/π`, catalogue known
`W^{≤1} ≥ 0.55100929` — is untouched; no general lower bound
is given here.  Here `W^{≤1}` is defined to include the
degree-zero term: `(avg f)^2 + ∑ i, (hat f i)^2`.

Proved shadows: orthogonality of the coordinate characters,
`W^{≤1} ≤ 1` for `±1`-valued functions (Bessel), dictators and
dominant-weight threshold functions have `W^{≤1} = 1`, the
two-variable AND has `W^{≤1} = 3/4`, each weight has the same
sign as the corresponding degree-one Fourier coefficient, and
`theta * avg f ≤ ∑ i, w i * hat f i` for a threshold
representation with weights `w` and threshold `theta`.
-/

namespace LtfSubcases

open Finset

variable {n : ℕ}

/-- The `i`-th coordinate character, `+1` on `true`, `-1` on
`false`. -/
def chi (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if x i then 1 else -1

/-- Average over the Boolean cube. -/
noncomputable def avg (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ) ^ n

/-- Degree-one Fourier coefficient. -/
noncomputable def hat (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  avg fun x => f x * chi i x

/-- Fourier weight of degree at most one, including degree
zero. -/
noncomputable def Wle1 (f : (Fin n → Bool) → ℝ) : ℝ :=
  (avg f) ^ 2 + ∑ i, (hat f i) ^ 2

/-- A linear threshold function in the `chi` encoding. -/
def IsLTF (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∃ theta : ℝ, ∀ x,
    f x = if theta ≤ ∑ i, w i * chi i x then 1 else -1

/-- `±1`-valued. -/
def BoolVal (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

theorem chi_sq (i : Fin n) (x : Fin n → Bool) :
    (chi i x) ^ 2 = 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_abs (i : Fin n) (x : Fin n → Bool) :
    |chi i x| = 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_eq (i : Fin n) (x : Fin n → Bool) :
    chi i x = 1 ∨ chi i x = -1 := by
  unfold chi
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Flip coordinate `i`. -/
def flip (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!(x i))

theorem flip_flip (i : Fin n) (x : Fin n → Bool) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem chi_flip_self (i : Fin n) (x : Fin n → Bool) :
    chi i (flip i x) = -chi i x := by
  unfold chi flip
  simp
  cases x i <;> simp

theorem chi_flip_of_ne {i j : Fin n} (h : j ≠ i)
    (x : Fin n → Bool) :
    chi j (flip i x) = chi j x := by
  unfold chi flip
  rw [Function.update_of_ne h]

/-- Flipping a coordinate as an equivalence of the cube. -/
def flipEquiv (i : Fin n) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

theorem sum_flip (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    ∑ x, g (flip i x) = ∑ x, g x :=
  Equiv.sum_comp (flipEquiv i) g

theorem card_cube : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
  simp [Finset.sum_const, Fintype.card_pi]

theorem sum_chi (i : Fin n) :
    ∑ x, chi i x = 0 := by
  have h := sum_flip i (chi i)
  simp only [chi_flip_self] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem sum_chi_mul (i j : Fin n) :
    ∑ x, chi i x * chi j x = if i = j then (2 : ℝ) ^ n else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have : ∀ x : Fin n → Bool, chi i x * chi i x = 1 := by
      intro x
      have := chi_sq i x
      nlinarith [this]
    simp [this]
  · rw [if_neg h]
    have hflip := sum_flip i (fun x => chi i x * chi j x)
    have hterm : ∀ x : Fin n → Bool,
        chi i (flip i x) * chi j (flip i x) =
          -(chi i x * chi j x) := by
      intro x
      rw [chi_flip_self, chi_flip_of_ne (Ne.symm h)]
      ring
    simp only [hterm] at hflip
    rw [Finset.sum_neg_distrib] at hflip
    linarith

theorem avg_const (c : ℝ) :
    avg (fun _ : Fin n → Bool => c) = c := by
  unfold avg
  rw [Finset.sum_const]
  simp [Fintype.card_pi, nsmul_eq_mul]

theorem avg_chi (i : Fin n) : avg (chi i) = 0 := by
  unfold avg
  rw [sum_chi]
  simp

theorem avg_chi_mul (i j : Fin n) :
    avg (fun x => chi i x * chi j x) = if i = j then 1 else 0 := by
  unfold avg
  rw [sum_chi_mul]
  split_ifs with h
  · field_simp
  · simp

theorem avg_add (f g : (Fin n → Bool) → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

theorem avg_sub (f g : (Fin n → Bool) → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_neg (f : (Fin n → Bool) → ℝ) :
    avg (fun x => -f x) = -avg f := by
  unfold avg
  rw [Finset.sum_neg_distrib]
  simp [neg_div]

theorem avg_const_mul (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

theorem avg_sum {ι : Type} [Fintype ι]
    (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i, g i x) = ∑ i, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_nonneg {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => hf x
  · positivity

theorem avg_mono {f g : (Fin n → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun x _ => h x

theorem hat_neg (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    hat (fun x => -f x) i = -hat f i := by
  unfold hat
  have : (fun x => -f x * chi i x) = fun x => -(f x * chi i x) := by
    funext x
    ring
  rw [this, avg_neg]

theorem Wle1_neg (f : (Fin n → Bool) → ℝ) :
    Wle1 (fun x => -f x) = Wle1 f := by
  unfold Wle1
  rw [avg_neg]
  simp [hat_neg]

theorem Wle1_nonneg (f : (Fin n → Bool) → ℝ) :
    0 ≤ Wle1 f := by
  unfold Wle1
  positivity

theorem avg_dictator (j : Fin n) : avg (chi j) = 0 :=
  avg_chi j

theorem hat_dictator (i j : Fin n) :
    hat (chi j) i = if i = j then 1 else 0 := by
  unfold hat
  have : (fun x => chi j x * chi i x) =
      fun x => chi i x * chi j x := by
    funext x
    ring
  rw [this, avg_chi_mul]

theorem Wle1_dictator (j : Fin n) : Wle1 (chi j) = 1 := by
  unfold Wle1
  rw [avg_dictator]
  simp [hat_dictator]

theorem Wle1_const (c : ℝ) :
    Wle1 (fun _ : Fin n → Bool => c) = c ^ 2 := by
  unfold Wle1 hat
  rw [avg_const]
  have h : ∀ i : Fin n,
      avg (fun x => c * chi i x) = 0 := by
    intro i
    rw [avg_const_mul, avg_chi, mul_zero]
  simp [h]

theorem boolVal_of_isLTF {f : (Fin n → Bool) → ℝ}
    (hf : IsLTF f) : BoolVal f := by
  obtain ⟨w, theta, hw⟩ := hf
  intro x
  rw [hw x]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isLTF_smul {f : (Fin n → Bool) → ℝ} (hf : IsLTF f)
    {c : ℝ} (hc : 0 < c) : IsLTF f := by
  obtain ⟨w, theta, hw⟩ := hf
  refine ⟨fun i => c * w i, c * theta, fun x => ?_⟩
  rw [hw x]
  have hsum : ∑ i, c * w i * chi i x =
      c * ∑ i, w i * chi i x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  by_cases h : theta ≤ ∑ i, w i * chi i x
  · rw [if_pos h, if_pos (by
      exact mul_le_mul_of_nonneg_left h hc.le)]
  · rw [if_neg h, if_neg (by
      intro hle
      apply h
      exact le_of_mul_le_mul_left hle hc)]

/-- The two-variable AND, in Fourier form. -/
noncomputable def and2 (x : Fin 2 → Bool) : ℝ :=
  (-1 + chi 0 x + chi 1 x + chi 0 x * chi 1 x) / 2

theorem isLTF_and2 : IsLTF and2 := by
  refine ⟨fun _ => 1, 1, fun x => ?_⟩
  have h0 : x 0 = true ∨ x 0 = false := by cases x 0 <;> simp
  have h1 : x 1 = true ∨ x 1 = false := by cases x 1 <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp only [and2, chi, h0, h1, Fin.sum_univ_two, ↓reduceIte] <;>
      norm_num

theorem avg_and2 : avg and2 = -1 / 2 := by
  have h : and2 = fun x =>
      (1 / 2) * (-1 + chi 0 x + chi 1 x + chi 0 x * chi 1 x) := by
    funext x
    unfold and2
    ring
  rw [h, avg_const_mul]
  have h2 : avg (fun x : Fin 2 → Bool =>
        -1 + chi 0 x + chi 1 x + chi 0 x * chi 1 x) = -1 := by
    have e1 : (fun x : Fin 2 → Bool =>
          -1 + chi 0 x + chi 1 x + chi 0 x * chi 1 x) =
        fun x => (-1 + chi 0 x + chi 1 x) + chi 0 x * chi 1 x := by
      funext x
      ring
    rw [e1, avg_add, avg_chi_mul]
    simp [avg_add, avg_const, avg_chi]
  rw [h2]
  norm_num

theorem hat_and2_zero : hat and2 0 = 1 / 2 := by
  unfold hat
  have h : (fun x => and2 x * chi 0 x) =
      fun x => (1 / 2) * (1 - chi 0 x + chi 0 x * chi 1 x + chi 1 x) := by
    funext x
    unfold and2
    have hs := chi_sq (0 : Fin 2) x
    have h01 : chi 0 x * chi 0 x = 1 := by nlinarith [hs]
    have h2 : chi 0 x * chi 0 x * chi 1 x = chi 1 x := by
      rw [h01, one_mul]
    field_simp
    linarith [h01, h2]
  rw [h, avg_const_mul]
  simp [avg_add, avg_sub, avg_const, avg_chi, avg_chi_mul]

theorem hat_and2_one : hat and2 1 = 1 / 2 := by
  unfold hat
  have h : (fun x => and2 x * chi 1 x) =
      fun x => (1 / 2) * (1 + chi 0 x + chi 0 x * chi 1 x - chi 1 x) := by
    funext x
    unfold and2
    have hs := chi_sq (1 : Fin 2) x
    have h11 : chi 1 x * chi 1 x = 1 := by nlinarith [hs]
    have h2 : chi 0 x * chi 1 x * chi 1 x = chi 0 x := by
      rw [mul_assoc, h11, mul_one]
    field_simp
    linarith [h11, h2]
  rw [h, avg_const_mul]
  simp [avg_add, avg_sub, avg_const, avg_chi, avg_chi_mul]

theorem hat_and2 (i : Fin 2) : hat and2 i = 1 / 2 := by
  fin_cases i
  · exact hat_and2_zero
  · exact hat_and2_one

theorem Wle1_and2 : Wle1 and2 = 3 / 4 := by
  unfold Wle1
  rw [avg_and2]
  simp [hat_and2]
  norm_num

/-- A dominant positive weight forces a dictator. -/
theorem eq_dictator_of_dominant {w : Fin n → ℝ} {theta : ℝ}
    {j : Fin n}
    (hj : |theta| + ∑ i ∈ Finset.univ \ {j}, |w i| < w j) :
    (fun x => if theta ≤ ∑ i, w i * chi i x then 1 else -1) =
      chi j := by
  funext x
  have hsplit : ∑ i, w i * chi i x =
      w j * chi j x + ∑ i ∈ Finset.univ \ {j}, w i * chi i x := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i => w i * chi i x) (Finset.mem_univ j)]
    congr 1
    apply Finset.sum_congr _ (fun i _ => rfl)
    ext i
    simp [Finset.mem_erase, and_comm]
  have hrest : |∑ i ∈ Finset.univ \ {j}, w i * chi i x| ≤
      ∑ i ∈ Finset.univ \ {j}, |w i| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, chi_abs, mul_one]
  rcases chi_eq j x with hc | hc
  · have hge : theta ≤ ∑ i, w i * chi i x := by
      rw [hsplit, hc, mul_one]
      have h1 : -∑ i ∈ Finset.univ \ {j}, |w i| ≤
          ∑ i ∈ Finset.univ \ {j}, w i * chi i x :=
        neg_le_of_abs_le hrest
      have h2 : theta ≤ |theta| := le_abs_self theta
      linarith
    rw [if_pos hge, hc]
  · have hlt : ∑ i, w i * chi i x < theta := by
      rw [hsplit, hc]
      have h1 : ∑ i ∈ Finset.univ \ {j}, w i * chi i x ≤
          ∑ i ∈ Finset.univ \ {j}, |w i| :=
        le_of_abs_le hrest
      have h2 : -|theta| ≤ theta := neg_abs_le theta
      linarith
    rw [if_neg (not_le_of_gt hlt), hc]

theorem Wle1_eq_one_of_dominant {f : (Fin n → Bool) → ℝ}
    {w : Fin n → ℝ} {theta : ℝ} {j : Fin n}
    (hf : ∀ x, f x =
      if theta ≤ ∑ i, w i * chi i x then 1 else -1)
    (hj : |theta| + ∑ i ∈ Finset.univ \ {j}, |w i| < w j) :
    Wle1 f = 1 := by
  have h : f = chi j := by
    funext x
    rw [hf x]
    have := eq_dictator_of_dominant hj
    exact congrFun this x
  rw [h, Wle1_dictator]

/-- Weighted degree-one coefficients recover the average of
`f` times the linear form. -/
theorem sum_weight_hat (f : (Fin n → Bool) → ℝ)
    (w : Fin n → ℝ) :
    ∑ i, w i * hat f i =
      avg fun x => f x * ∑ i, w i * chi i x := by
  have hpoint : (fun x => f x * ∑ i, w i * chi i x) =
      fun x => ∑ i, w i * (f x * chi i x) := by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpoint, avg_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_const_mul]
  rfl


theorem theta_mul_avg_le {f : (Fin n → Bool) → ℝ}
    {w : Fin n → ℝ} {theta : ℝ}
    (hf : ∀ x, f x =
      if theta ≤ ∑ i, w i * chi i x then 1 else -1) :
    theta * avg f ≤ ∑ i, w i * hat f i := by
  rw [sum_weight_hat]
  have hpoint : ∀ x, theta * f x ≤
      f x * ∑ i, w i * chi i x := by
    intro x
    rw [hf x]
    by_cases h : theta ≤ ∑ i, w i * chi i x
    · rw [if_pos h]
      simpa using h
    · rw [if_neg h]
      have hlt : ∑ i, w i * chi i x < theta := lt_of_not_ge h
      linarith
  have h := avg_mono hpoint
  rwa [avg_const_mul] at h

/-- Each weight has the same sign as the corresponding
degree-one Fourier coefficient. -/
theorem mul_hat_nonneg {f : (Fin n → Bool) → ℝ}
    {w : Fin n → ℝ} {theta : ℝ}
    (hf : ∀ x, f x =
      if theta ≤ ∑ i, w i * chi i x then 1 else -1)
    (i : Fin n) : 0 ≤ w i * hat f i := by
  have hsplit : ∀ x, ∑ k, w k * chi k x =
      w i * chi i x +
        ∑ k ∈ Finset.univ \ {i}, w k * chi k x := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ
      (fun k => w k * chi k x) (Finset.mem_univ i)]
    congr 1
    apply Finset.sum_congr _ (fun k _ => rfl)
    ext k
    simp [Finset.mem_erase, and_comm]
  have hSflip : ∀ x, ∑ k, w k * chi k (flip i x) =
      (∑ k, w k * chi k x) - 2 * w i * chi i x := by
    intro x
    rw [hsplit (flip i x), hsplit x, chi_flip_self]
    have hrest : ∑ k ∈ Finset.univ \ {i}, w k * chi k (flip i x) =
        ∑ k ∈ Finset.univ \ {i}, w k * chi k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkne : k ≠ i := by
        simpa using (Finset.mem_sdiff.mp hk).2
      rw [chi_flip_of_ne hkne]
    rw [hrest]
    ring
  have hfmono : ∀ x y, (∑ k, w k * chi k x) ≤
        ∑ k, w k * chi k y → f x ≤ f y := by
    intro x y hxy
    rw [hf x, hf y]
    by_cases hx : theta ≤ ∑ k, w k * chi k x
    · rw [if_pos hx, if_pos (le_trans hx hxy)]
    · rw [if_neg hx]
      split_ifs <;> norm_num
  have hpoint : ∀ x, 0 ≤ w i *
      (f x * chi i x + f (flip i x) * chi i (flip i x)) := by
    intro x
    rw [chi_flip_self]
    have heq : w i * (f x * chi i x + f (flip i x) * -chi i x) =
        (w i * chi i x) * (f x - f (flip i x)) := by ring
    rw [heq]
    by_cases h : 0 ≤ w i * chi i x
    · have hle : ∑ k, w k * chi k (flip i x) ≤
          ∑ k, w k * chi k x := by
        rw [hSflip]
        linarith
      exact mul_nonneg h (sub_nonneg.mpr (hfmono _ _ hle))
    · have hle : ∑ k, w k * chi k x ≤
          ∑ k, w k * chi k (flip i x) := by
        rw [hSflip]
        have h' : w i * chi i x ≤ 0 := le_of_not_ge h
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h)
        (sub_nonpos.mpr (hfmono _ _ hle))
  have hsum : 0 ≤ ∑ x, w i *
      (f x * chi i x + f (flip i x) * chi i (flip i x)) :=
    Finset.sum_nonneg fun x _ => hpoint x
  have hsum_eq : ∑ x, w i *
        (f x * chi i x + f (flip i x) * chi i (flip i x)) =
      2 * (w i * ∑ x, f x * chi i x) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_flip i (fun x => f x * chi i x)]
    ring
  rw [hsum_eq] at hsum
  have hwi : 0 ≤ w i * ∑ x, f x * chi i x := by linarith
  have heq : w i * hat f i =
      (w i * ∑ x, f x * chi i x) / (2 : ℝ) ^ n := by
    unfold hat avg
    ring
  rw [heq]
  exact div_nonneg hwi (by positivity)

/-- Bessel: degree at most one Fourier weight of a
`±1`-valued function is at most one. -/
theorem Wle1_le_one {f : (Fin n → Bool) → ℝ}
    (hf : BoolVal f) : Wle1 f ≤ 1 := by
  have hsq : avg (fun x => (f x) ^ 2) = 1 := by
    have h : (fun x => (f x) ^ 2) = fun _ => (1 : ℝ) := by
      funext x
      rcases hf x with h | h <;> rw [h] <;> norm_num
    rw [h, avg_const]
  have hT : avg (fun x => ∑ i, hat f i * chi i x) = 0 := by
    rw [avg_sum]
    simp [avg_const_mul, avg_chi]
  have hfT : avg (fun x => f x * ∑ i, hat f i * chi i x) =
      ∑ i, (hat f i) ^ 2 := by
    rw [← sum_weight_hat]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hTT : avg (fun x => (∑ i, hat f i * chi i x) ^ 2) =
      ∑ i, (hat f i) ^ 2 := by
    have hpoint : (fun x => (∑ i, hat f i * chi i x) ^ 2) =
        fun x => ∑ i, ∑ j,
          (hat f i * hat f j) * (chi i x * chi j x) := by
      funext x
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hpoint, avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum]
    have hterm : ∀ j : Fin n,
        avg (fun x => (hat f i * hat f j) * (chi i x * chi j x)) =
          if j = i then (hat f i) ^ 2 else 0 := by
      intro j
      rw [avg_const_mul, avg_chi_mul]
      by_cases h : i = j
      · subst h
        simp [sq]
      · have hji : j ≠ i := Ne.symm h
        simp [h, hji]
    simp [hterm]
  have hexpand :
      avg (fun x => (f x - avg f - ∑ i, hat f i * chi i x) ^ 2) =
        1 - Wle1 f := by
    have hpoint : (fun x =>
          (f x - avg f - ∑ i, hat f i * chi i x) ^ 2) =
        fun x => (f x) ^ 2 + (avg f) ^ 2 +
          (∑ i, hat f i * chi i x) ^ 2 -
          2 * avg f * f x -
          2 * (f x * ∑ i, hat f i * chi i x) +
          2 * avg f * (∑ i, hat f i * chi i x) := by
      funext x
      ring
    rw [hpoint]
    simp only [avg_add, avg_sub, avg_const_mul, avg_const,
      hsq, hT, hfT, hTT]
    unfold Wle1
    ring
  have hnonneg : 0 ≤
      avg (fun x => (f x - avg f - ∑ i, hat f i * chi i x) ^ 2) :=
    avg_nonneg fun x => sq_nonneg _
  rw [hexpand] at hnonneg
  linarith

theorem main_subcase {f : (Fin n → Bool) → ℝ}
    (hf : IsLTF f) :
    Wle1 f ≤ 1 ∧
      ∀ w : Fin n → ℝ, ∀ theta : ℝ,
        (∀ x, f x =
          if theta ≤ ∑ i, w i * chi i x then 1 else -1) →
        (∀ i, 0 ≤ w i * hat f i) ∧
          theta * avg f ≤ ∑ i, w i * hat f i := by
  refine ⟨Wle1_le_one (boolVal_of_isLTF hf), fun w theta hw => ?_⟩
  exact ⟨fun i => mul_hat_nonneg hw i, theta_mul_avg_le hw⟩

#print axioms chi_sq
#print axioms sum_chi
#print axioms sum_chi_mul
#print axioms avg_chi_mul
#print axioms Wle1_dictator
#print axioms Wle1_const
#print axioms isLTF_smul
#print axioms isLTF_and2
#print axioms Wle1_and2
#print axioms Wle1_eq_one_of_dominant
#print axioms sum_weight_hat
#print axioms theta_mul_avg_le
#print axioms mul_hat_nonneg
#print axioms Wle1_le_one
#print axioms main_subcase

end LtfSubcases
