import Mathlib.Tactic

/-!
# Mansour's conjecture — subcases (non-progress)

Stated problem: Fourier concentration of DNF formulas (Mansour's
conjecture).  This file uses its own explicit definitions and is
**not** claimed as a proof of the posed target: no concentration
degree bound in terms of the number of terms and the error is given.
Known from the catalogue: concentration at degree
`(t/ε)^{O(log log (t/ε) · log (1/ε))}` (Mansour 1995), with the
conjecture known for read-`k` DNFs with small `k`.

What is proved is the elementary landscape.  Assignments are
`Fin n → Bool`, characters `chi S` are products of signs, and the
Fourier coefficient `fhat f S` is the average of `f * chi S`.
Flipping a coordinate in `S` negates `chi S`, so a function invariant
under that flip has vanishing coefficient at `S`.  Hence a function
depending only on coordinates `U` has no Fourier mass outside `U`:
a single term of width `w` has exact Fourier degree at most `w`, a
DNF whose terms use only coordinates in `U` has exact degree at most
`|U|`, and every function has exact degree at most `n`.  Tail mass
beyond degree `d` is antitone in `d`, coefficients of a
`[-1,1]`-valued function are at most `1` in absolute value, and the
characters are orthonormal at the level of individual coefficients
(`fhat (chi T) S` is `1` if `S = T` and `0` otherwise).

Genuine attempt (side probes, not formalised, mansour97_search.py):
exact Walsh spectra of random `t`-term DNFs.  The degree needed for
tail mass at most `0.01` averaged `4.83` (`n=12, t=4`, width 3),
`5.80` (`t=8`), `6.96` (`n=14, t=16`, width 3), `7.00` (width 4)
and `8.00` (`n=16, t=32`, width 5), maxima one above the means,
against `log2 (t/0.01)` between `8.64` and `11.64`.  Tribes formulas
needed degree `5`–`6` at error `0.01`; a single term of width `w`
has exact support degree `w` but already concentrates at degree
`3`–`4` for `w = 5, 8`.  No concentration bound and no
counterexample were found; random DNFs concentrate well below the
logarithmic scale at these sizes.
-/

namespace MansourSubcases

variable {n : ℕ}

/-- Sign of a Boolean value. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Fourier character of a set of coordinates. -/
def chi (S : Finset (Fin n)) (α : Fin n → Bool) : ℝ :=
  ∏ j ∈ S, sign (α j)

/-- Flip one coordinate of an assignment. -/
def flip (α : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update α i (!α i)

/-- Fourier coefficient: average of `f * chi S`. -/
noncomputable def fhat (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ α, f α * chi S α

/-- `f` depends only on the coordinates in `U`. -/
def DependsOn (f : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) : Prop :=
  ∀ α β, (∀ i ∈ U, α i = β i) → f α = f β

/-- Fourier tail mass beyond degree `d`. -/
noncomputable def tail (f : (Fin n → Bool) → ℝ) (d : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S => d < S.card), (fhat f S) ^ 2

/-- Indicator of a term: all literals in `S` match `a`. -/
def termInd (S : Finset (Fin n)) (a : Fin n → Bool) (α : Fin n → Bool) : ℝ :=
  if ∀ i ∈ S, α i = a i then 1 else 0

/-- Indicator of a DNF: some term is satisfied. -/
def dnfInd (terms : List (Finset (Fin n) × (Fin n → Bool)))
    (α : Fin n → Bool) : ℝ :=
  if ∃ t ∈ terms, ∀ i ∈ t.1, α i = t.2 i then 1 else 0

theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

theorem sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by
  cases b <;> simp [sign]

theorem abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

theorem chi_empty (α : Fin n → Bool) : chi (∅ : Finset (Fin n)) α = 1 := by
  simp [chi]

theorem chi_sq (S : Finset (Fin n)) (α : Fin n → Bool) :
    (chi S α) ^ 2 = 1 := by
  rw [chi, ← Finset.prod_pow]
  exact Finset.prod_eq_one (fun j _ => sign_sq (α j))

theorem abs_chi (S : Finset (Fin n)) (α : Fin n → Bool) :
    |chi S α| = 1 := by
  rw [chi, Finset.abs_prod]
  exact Finset.prod_eq_one (fun j _ => abs_sign (α j))

theorem flip_flip (α : Fin n → Bool) (i : Fin n) :
    flip (flip α i) i = α := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem flip_ne (α : Fin n → Bool) (i : Fin n) : flip α i ≠ α := by
  intro h
  have hi := congrFun h i
  simp [flip] at hi

theorem chi_flip_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (α : Fin n → Bool) : chi S (flip α i) = -chi S α := by
  have h1 : chi S α = sign (α i) * ∏ j ∈ S.erase i, sign (α j) :=
    (Finset.mul_prod_erase S _ hi).symm
  have h2 : chi S (flip α i)
      = sign (!α i) * ∏ j ∈ S.erase i, sign (α j) := by
    rw [chi, ← Finset.mul_prod_erase S _ hi]
    congr 1
    · simp [flip]
    · apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flip, Function.update_of_ne hji]
  rw [h1, h2, sign_not]
  ring

theorem chi_flip_of_not_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (α : Fin n → Bool) : chi S (flip α i) = chi S α := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [flip, Function.update_of_ne hji]

/-- A function negated by flipping `i` sums to zero over all assignments. -/
theorem sum_eq_zero_of_flip (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (hg : ∀ α, g (flip α i) = -g α) : ∑ α, g α = 0 := by
  apply Finset.sum_involution (fun α _ => flip α i)
  · intro α _
    rw [hg α]
    ring
  · intro α _ _
    exact flip_ne α i
  · intro α _
    exact Finset.mem_univ _
  · intro α _
    exact flip_flip α i

/-- Invariance under a flip inside `S` kills the coefficient at `S`. -/
theorem fhat_eq_zero_of_invariant {f : (Fin n → Bool) → ℝ}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (hf : ∀ α, f (flip α i) = f α) : fhat f S = 0 := by
  unfold fhat
  have hsum : ∑ α, f α * chi S α = 0 := by
    apply sum_eq_zero_of_flip _ i
    intro α
    rw [hf α, chi_flip_of_mem hi α]
    ring
  rw [hsum, mul_zero]

theorem fhat_const_of_nonempty (c : ℝ) {S : Finset (Fin n)}
    (hS : S.Nonempty) : fhat (fun _ => c) S = 0 := by
  obtain ⟨i, hi⟩ := hS
  exact fhat_eq_zero_of_invariant hi (fun _ => rfl)

theorem fhat_chi_self (S : Finset (Fin n)) : fhat (chi S) S = 1 := by
  unfold fhat
  have hsum : ∑ α, chi S α * chi S α = (2 ^ n : ℝ) := by
    have h1 : ∀ α : Fin n → Bool, chi S α * chi S α = 1 := by
      intro α
      have := chi_sq S α
      nlinarith [this]
    rw [Finset.sum_congr rfl (fun α _ => h1 α)]
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum]
  field_simp

theorem fhat_chi_of_ne {S T : Finset (Fin n)} (h : S ≠ T) :
    fhat (chi T) S = 0 := by
  by_cases hsub : S ⊆ T
  · -- some i ∈ T \ S; use symmetry of the coefficient
    obtain ⟨i, hiT, hiS⟩ : ∃ i, i ∈ T ∧ i ∉ S := by
      by_contra hcon
      push Not at hcon
      exact h (Finset.Subset.antisymm hsub (fun i hi => hcon i hi))
    have hsymm : fhat (chi T) S = fhat (chi S) T := by
      unfold fhat
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      ring
    rw [hsymm]
    exact fhat_eq_zero_of_invariant hiT
      (fun α => chi_flip_of_not_mem hiS α)
  · obtain ⟨i, hiS, hiT⟩ : ∃ i, i ∈ S ∧ i ∉ T := by
      by_contra hcon
      push Not at hcon
      exact hsub (fun i hi => hcon i hi)
    exact fhat_eq_zero_of_invariant hiS
      (fun α => chi_flip_of_not_mem hiT α)

/-- Depending only on `U` kills every coefficient not contained in `U`. -/
theorem fhat_eq_zero_of_dependsOn {f : (Fin n → Bool) → ℝ}
    {U T : Finset (Fin n)} (hf : DependsOn f U) (hT : ¬ T ⊆ U) :
    fhat f T = 0 := by
  obtain ⟨i, hiT, hiU⟩ : ∃ i, i ∈ T ∧ i ∉ U := by
    by_contra hcon
    push Not at hcon
    exact hT (fun i hi => hcon i hi)
  apply fhat_eq_zero_of_invariant hiT
  intro α
  apply hf
  intro j hj
  have hji : j ≠ i := fun h => hiU (h ▸ hj)
  simp [flip, Function.update_of_ne hji]

theorem termInd_dependsOn (S : Finset (Fin n)) (a : Fin n → Bool) :
    DependsOn (termInd S a) S := by
  intro α β h
  unfold termInd
  congr 1
  apply propext
  constructor
  · intro hsat i hi
    rw [← h i hi]
    exact hsat i hi
  · intro hsat i hi
    rw [h i hi]
    exact hsat i hi

/-- A term of width `w` has no Fourier mass above degree `w`. -/
theorem fhat_termInd_eq_zero_of_card_lt {S T : Finset (Fin n)}
    (a : Fin n → Bool) (h : S.card < T.card) :
    fhat (termInd S a) T = 0 := by
  apply fhat_eq_zero_of_dependsOn (termInd_dependsOn S a)
  intro hsub
  have := Finset.card_le_card hsub
  omega

/-- A DNF all of whose terms avoid coordinate `i` is flip-invariant at `i`. -/
theorem dnfInd_flip_of_forall_not_mem
    (terms : List (Finset (Fin n) × (Fin n → Bool))) {i : Fin n}
    (hi : ∀ t ∈ terms, i ∉ t.1) (α : Fin n → Bool) :
    dnfInd terms (flip α i) = dnfInd terms α := by
  unfold dnfInd
  congr 1
  apply propext
  constructor
  · rintro ⟨t, ht, hsat⟩
    refine ⟨t, ht, fun j hj => ?_⟩
    have hji : j ≠ i := fun h => hi t ht (h ▸ hj)
    have := hsat j hj
    simpa [flip, Function.update_of_ne hji] using this
  · rintro ⟨t, ht, hsat⟩
    refine ⟨t, ht, fun j hj => ?_⟩
    have hji : j ≠ i := fun h => hi t ht (h ▸ hj)
    have := hsat j hj
    simpa [flip, Function.update_of_ne hji] using this

theorem tail_antitone (f : (Fin n → Bool) → ℝ) {d e : ℕ} (h : d ≤ e) :
    tail f e ≤ tail f d := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  · intro S _ _
    exact sq_nonneg _

/-- Exact concentration: depending on `U` gives zero tail beyond `|U|`. -/
theorem tail_eq_zero_of_dependsOn {f : (Fin n → Bool) → ℝ}
    {U : Finset (Fin n)} {d : ℕ} (hf : DependsOn f U) (hd : U.card ≤ d) :
    tail f d = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have h0 : fhat f S = 0 := by
    apply fhat_eq_zero_of_dependsOn hf
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [h0]
  norm_num

theorem tail_eq_zero_card (f : (Fin n → Bool) → ℝ) : tail f n = 0 := by
  apply tail_eq_zero_of_dependsOn (U := Finset.univ) _ (by simp)
  intro α β h
  congr 1
  funext i
  exact h i (Finset.mem_univ i)

theorem fhat_abs_le_one {f : (Fin n → Bool) → ℝ}
    (hf : ∀ α, |f α| ≤ 1) (S : Finset (Fin n)) : |fhat f S| ≤ 1 := by
  unfold fhat
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  calc |(2 ^ n : ℝ)⁻¹ * ∑ α, f α * chi S α|
      ≤ (2 ^ n : ℝ)⁻¹ * ∑ α, |f α * chi S α| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 ^ n : ℝ)⁻¹)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ _α : Fin n → Bool, (1 : ℝ) := by
        gcongr with α _
        rw [abs_mul, abs_chi, mul_one]
        exact hf α
    _ = 1 := by
        simp [Finset.sum_const, Finset.card_univ]

/-- `ε`-concentration at degree `d`, and its monotonicity. -/
def Concentrated (f : (Fin n → Bool) → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  tail f d ≤ ε

theorem concentrated_mono_degree {f : (Fin n → Bool) → ℝ} {d e : ℕ}
    {ε : ℝ} (h : Concentrated f d ε) (hde : d ≤ e) :
    Concentrated f e ε :=
  le_trans (tail_antitone f hde) h

theorem concentrated_of_dependsOn {f : (Fin n → Bool) → ℝ}
    {U : Finset (Fin n)} (hf : DependsOn f U) :
    Concentrated f U.card 0 := by
  unfold Concentrated
  rw [tail_eq_zero_of_dependsOn hf le_rfl]

theorem main_subcase :
    (∀ (S T : Finset (Fin n)) (a : Fin n → Bool),
      S.card < T.card → fhat (termInd S a) T = 0)
    ∧ (∀ (f : (Fin n → Bool) → ℝ) (U : Finset (Fin n)),
      DependsOn f U → Concentrated f U.card 0)
    ∧ (∀ S : Finset (Fin n), fhat (chi S) S = 1)
    ∧ (∀ f : (Fin n → Bool) → ℝ, tail f n = 0) := by
  refine ⟨fun S T a h => fhat_termInd_eq_zero_of_card_lt a h,
    fun f U hf => concentrated_of_dependsOn hf,
    fun S => fhat_chi_self S,
    fun f => tail_eq_zero_card f⟩

#print axioms sign_not
#print axioms chi_sq
#print axioms chi_flip_of_mem
#print axioms sum_eq_zero_of_flip
#print axioms fhat_eq_zero_of_invariant
#print axioms fhat_const_of_nonempty
#print axioms fhat_chi_self
#print axioms fhat_chi_of_ne
#print axioms fhat_eq_zero_of_dependsOn
#print axioms fhat_termInd_eq_zero_of_card_lt
#print axioms dnfInd_flip_of_forall_not_mem
#print axioms tail_antitone
#print axioms tail_eq_zero_of_dependsOn
#print axioms tail_eq_zero_card
#print axioms fhat_abs_le_one
#print axioms concentrated_of_dependsOn
#print axioms main_subcase

end MansourSubcases
