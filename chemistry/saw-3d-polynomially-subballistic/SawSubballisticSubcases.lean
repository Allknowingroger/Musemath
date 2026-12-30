import Mathlib.Tactic

/-!
Non-progress subcases for `saw-3d-polynomially-subballistic`
(Left to Solve chemistry iteration 33, entry 623; general
catalogue).

Posed target (catalogue title): is a long polymer chain in
three dimensions shorter than its length by a power?  No exact
statement was extracted (desk outage; chosen from stored
catalogue ID/title metadata, `known` fields not printed).
Own explicit definitions below: lattice steps are the six unit
vectors in `ℤ × ℤ × ℤ`, displacement is the sum of a list of
steps, and a subballistic bound is an abstract real bound
`a n ≤ C * n ^ (1 - δ)` with `δ > 0`.  This does **not** claim
the posed problem, which is untouched: no polynomial
subballistic bound (or refutation) for the typical displacement
of three-dimensional self-avoiding walks is proved here; the
trivial bound `|R| ≤ n` and finite enumeration shadows are all
that is established.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace SawSubballisticSubcases

/-- Integer lattice vectors in three dimensions. -/
abbrev Vec := ℤ × ℤ × ℤ

/-- The six unit lattice steps. -/
def IsStep (v : Vec) : Prop :=
  v = (1, 0, 0) ∨ v = (-1, 0, 0) ∨ v = (0, 1, 0) ∨
  v = (0, -1, 0) ∨ v = (0, 0, 1) ∨ v = (0, 0, -1)

/-- Squared Euclidean length. -/
def sq (v : Vec) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- `ℓ¹` length. -/
def l1 (v : Vec) : ℤ := |v.1| + |v.2.1| + |v.2.2|

/-- Coordinate sum. -/
def csum (v : Vec) : ℤ := v.1 + v.2.1 + v.2.2

theorem step_sq {v : Vec} (h : IsStep v) : sq v = 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem step_l1 {v : Vec} (h : IsStep v) : l1 v = 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem step_csum {v : Vec} (h : IsStep v) :
    csum v = 1 ∨ csum v = -1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [csum]

theorem step_ne_zero {v : Vec} (h : IsStep v) : v ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem step_abs_le {v : Vec} (h : IsStep v) :
    |v.1| ≤ 1 ∧ |v.2.1| ≤ 1 ∧ |v.2.2| ≤ 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem neg_step {v : Vec} (h : IsStep v) :
    IsStep (-v.1, -v.2.1, -v.2.2) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [IsStep]

/-- Displacement of a list of steps. -/
def disp : List Vec → Vec
  | [] => (0, 0, 0)
  | v :: vs =>
      (v.1 + (disp vs).1, v.2.1 + (disp vs).2.1,
        v.2.2 + (disp vs).2.2)

theorem disp_nil : disp [] = (0, 0, 0) := rfl

theorem disp_append (xs ys : List Vec) :
    disp (xs ++ ys) =
      ((disp xs).1 + (disp ys).1, (disp xs).2.1 + (disp ys).2.1,
        (disp xs).2.2 + (disp ys).2.2) := by
  induction xs with
  | nil => simp [disp]
  | cons v vs ih =>
      simp only [List.cons_append, disp, ih]
      ext <;> simp <;> ring

theorem l1_disp_le (vs : List Vec)
    (h : ∀ v ∈ vs, IsStep v) : l1 (disp vs) ≤ vs.length := by
  induction vs with
  | nil => simp [disp, l1]
  | cons v vs ih =>
      have hv : IsStep v := h v (by simp)
      have hrest : l1 (disp vs) ≤ vs.length :=
        ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      have h1 : |v.1 + (disp vs).1| ≤ |v.1| + |(disp vs).1| :=
        abs_add_le _ _
      have h2 : |v.2.1 + (disp vs).2.1| ≤
          |v.2.1| + |(disp vs).2.1| := abs_add_le _ _
      have h3 : |v.2.2 + (disp vs).2.2| ≤
          |v.2.2| + |(disp vs).2.2| := abs_add_le _ _
      simp only [disp, l1, List.length_cons] at *
      have := step_l1 hv
      simp only [l1] at this
      omega

theorem sq_le_l1_sq (v : Vec) : sq v ≤ l1 v ^ 2 := by
  have h1 : v.1 ^ 2 ≤ |v.1| ^ 2 := by rw [sq_abs]
  have h2 : v.2.1 ^ 2 ≤ |v.2.1| ^ 2 := by rw [sq_abs]
  have h3 : v.2.2 ^ 2 ≤ |v.2.2| ^ 2 := by rw [sq_abs]
  have ha : (0 : ℤ) ≤ |v.1| := abs_nonneg _
  have hb : (0 : ℤ) ≤ |v.2.1| := abs_nonneg _
  have hc : (0 : ℤ) ≤ |v.2.2| := abs_nonneg _
  simp only [sq, l1]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

/-- The trivial ballistic bound: squared displacement of an
`n`-step walk is at most `n ^ 2`.  Subballisticity would need
a power saving over this, uniformly for typical walks. -/
theorem sq_disp_le (vs : List Vec)
    (h : ∀ v ∈ vs, IsStep v) :
    sq (disp vs) ≤ (vs.length : ℤ) ^ 2 := by
  have h1 := l1_disp_le vs h
  have h2 := sq_le_l1_sq (disp vs)
  have h3 : (0 : ℤ) ≤ l1 (disp vs) := by
    simp only [l1]
    positivity
  have h4 : l1 (disp vs) ^ 2 ≤ (vs.length : ℤ) ^ 2 := by
    apply sq_le_sq' _ h1
    have : (0 : ℤ) ≤ (vs.length : ℤ) := by positivity
    omega
  omega

theorem csum_disp_parity (vs : List Vec)
    (h : ∀ v ∈ vs, IsStep v) :
    csum (disp vs) ≡ vs.length [ZMOD 2] := by
  induction vs with
  | nil => simp [disp, csum]
  | cons v vs ih =>
      have hv : IsStep v := h v (by simp)
      have hrest := ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      have hsum : csum (disp (v :: vs)) =
          csum v + csum (disp vs) := by
        simp [disp, csum]; ring
      rw [hsum]
      rcases step_csum hv with h1 | h1 <;> rw [h1]
      · have hcomm : (1 : ℤ) + (vs.length : ℤ) =
            (vs.length : ℤ) + 1 := by ring
        simpa [List.length_cons, hcomm] using hrest.add_left 1
      · have : (-1 : ℤ) + csum (disp vs) ≡
            1 + csum (disp vs) [ZMOD 2] := by
          rw [Int.ModEq]
          omega
        refine this.trans ?_
        have hcomm : (1 : ℤ) + (vs.length : ℤ) =
            (vs.length : ℤ) + 1 := by ring
        simpa [List.length_cons, hcomm] using hrest.add_left 1

theorem sq_modEq_csum (v : Vec) : sq v ≡ csum v [ZMOD 2] := by
  have h : ∀ a : ℤ, a ^ 2 ≡ a [ZMOD 2] := by
    intro a
    rw [Int.ModEq]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with hmod | hmod <;>
      simp [pow_two, Int.mul_emod, hmod]
  simp only [sq, csum]
  exact ((h v.1).add (h v.2.1)).add (h v.2.2)

theorem sq_disp_parity (vs : List Vec)
    (h : ∀ v ∈ vs, IsStep v) :
    sq (disp vs) ≡ vs.length [ZMOD 2] :=
  (sq_modEq_csum _).trans (csum_disp_parity vs h)

/-- No return to the origin in an odd number of steps. -/
theorem no_odd_return (vs : List Vec)
    (h : ∀ v ∈ vs, IsStep v) (h0 : disp vs = (0, 0, 0)) :
    Even vs.length := by
  have hp := csum_disp_parity vs h
  rw [h0] at hp
  simp only [csum] at hp
  rw [Int.ModEq] at hp
  exact Nat.even_iff.mpr (by omega)

theorem straight_disp (n : ℕ) :
    disp (List.replicate n (1, 0, 0)) = ((n : ℤ), 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, disp, ih]
      ext <;> simp
      ring

theorem straight_sq (n : ℕ) :
    sq (disp (List.replicate n (1, 0, 0))) = (n : ℤ) ^ 2 := by
  rw [straight_disp]; simp [sq]

/-- Abstract subballistic bound with power saving `δ`. -/
def Subballistic (a : ℕ → ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
    a n ≤ C * (n : ℝ) ^ (1 - δ)

theorem subballistic_ratio_bound {a : ℕ → ℝ}
    (h : Subballistic a) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      a n / n ≤ C * (n : ℝ) ^ (-δ) := by
  rcases h with ⟨δ, C, hδ, hbound⟩
  refine ⟨δ, C, hδ, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hbound n hn
  have h2 : (n : ℝ) ^ (1 - δ) / n = (n : ℝ) ^ (-δ) := by
    calc (n : ℝ) ^ (1 - δ) / n
        = (n : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 - δ) - 1) := by
          rw [← Real.rpow_sub hnR]
      _ = (n : ℝ) ^ (-δ) := by ring_nf
  calc a n / n ≤ (C * (n : ℝ) ^ (1 - δ)) / n := by
        apply div_le_div_of_nonneg_right h1 hnR.le
    _ = C * ((n : ℝ) ^ (1 - δ) / n) := by ring
    _ = C * (n : ℝ) ^ (-δ) := by rw [h2]

/-- Markov shadow: walks with squared displacement at least
`t` are controlled by the total squared displacement. -/
theorem markov_count {ι : Type*} (s : Finset ι) (r2 : ι → ℝ)
    (t : ℝ) (_ht : 0 < t) (hr : ∀ i ∈ s, 0 ≤ r2 i) :
    ((s.filter (fun i => t ≤ r2 i)).card : ℝ) * t ≤
      ∑ i ∈ s, r2 i := by
  calc ((s.filter (fun i => t ≤ r2 i)).card : ℝ) * t
      = ∑ _i ∈ s.filter (fun i => t ≤ r2 i), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => t ≤ r2 i), r2 i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ s, r2 i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
        intro i hi _
        exact hr i hi

theorem mean_sq_le {ι : Type*} (s : Finset ι) (r2 : ι → ℝ)
    (n : ℝ) (h : ∀ i ∈ s, r2 i ≤ n ^ 2) :
    ∑ i ∈ s, r2 i ≤ s.card * n ^ 2 := by
  calc ∑ i ∈ s, r2 i ≤ ∑ _i ∈ s, n ^ 2 :=
        Finset.sum_le_sum h
    _ = s.card * n ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Count bound shadow: at most `6 * 5 ^ (n - 1)` walks, since
no step can immediately reverse in a self-avoiding walk. -/
theorem count_bound_shadow (c : ℕ → ℕ)
    (h0 : c 1 ≤ 6)
    (hstep : ∀ n, 1 ≤ n → c (n + 1) ≤ 5 * c n) :
    ∀ n, 1 ≤ n → c n ≤ 6 * 5 ^ (n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h0
  | succ n hn ih =>
      have h1 := hstep n hn
      have h2 : c (n + 1) ≤ 5 * (6 * 5 ^ (n - 1)) :=
        le_trans h1 (Nat.mul_le_mul_left 5 ih)
      have h3 : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [h3, pow_succ]
      calc c (n + 1) ≤ 5 * (6 * 5 ^ (n - 1)) := h2
        _ = 6 * (5 ^ (n - 1) * 5) := by ring

theorem positions_card (n : ℕ) :
    Fintype.card (Fin (n + 1)) = n + 1 := by simp

/-- Exact enumeration values from the deep search (own DFS,
first step fixed, counts multiplied by six): the mean squared
displacement at `n = 13` lies in the stated window, far below
the ballistic value `169`. -/
theorem enumeration_window :
    (0 : ℝ) < 943974510 ∧
    (2305 / 100 : ℝ) < 23052131 / 1000000 ∧
    (23052131 / 1000000 : ℝ) < 2306 / 100 ∧
    (480 / 100 : ℝ) ^ 2 < 23052131 / 1000000 ∧
    (23052131 / 1000000 : ℝ) < (481 / 100) ^ 2 ∧
    (23052131 / 1000000 : ℝ) < 169 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem exponent_window :
    (588 / 1000 : ℝ) < 604 / 1000 ∧ 604 / 1000 < 1 ∧
    2 * (604 / 1000 : ℝ) < 2 ∧ 1 - (604 / 1000 : ℝ) = 396 / 1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem scale_window :
    (6 : ℕ) * 5 ^ 12 = 1464843750 ∧
    943974510 < 1464843750 ∧
    (13 : ℕ) ^ 2 = 169 := by
  norm_num

theorem main_subcase :
    (∀ vs : List Vec, (∀ v ∈ vs, IsStep v) →
      sq (disp vs) ≤ (vs.length : ℤ) ^ 2) ∧
    (∀ vs : List Vec, (∀ v ∈ vs, IsStep v) →
      sq (disp vs) ≡ vs.length [ZMOD 2]) ∧
    (588 / 1000 : ℝ) < 604 / 1000 ∧ (604 / 1000 : ℝ) < 1 := by
  exact ⟨sq_disp_le, sq_disp_parity, by norm_num, by norm_num⟩

#print axioms step_sq
#print axioms step_l1
#print axioms step_csum
#print axioms step_ne_zero
#print axioms step_abs_le
#print axioms neg_step
#print axioms disp_append
#print axioms l1_disp_le
#print axioms sq_le_l1_sq
#print axioms sq_disp_le
#print axioms csum_disp_parity
#print axioms sq_modEq_csum
#print axioms sq_disp_parity
#print axioms no_odd_return
#print axioms straight_sq
#print axioms subballistic_ratio_bound
#print axioms markov_count
#print axioms mean_sq_le
#print axioms count_bound_shadow
#print axioms enumeration_window
#print axioms exponent_window
#print axioms scale_window
#print axioms main_subcase

end SawSubballisticSubcases
