import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
Non-progress subcases for `anti-recurrence-automatic` (Clergyman's
conjecture: anti-recurrence numbers come from an automaton.
Catalogue known: true under a condition on `c`; proved for
`(1,1)`, `(1,1,1)`, `(1,1,1,1)`, `(1,2)`, `(2,1)`).

Own explicit definitions only, in zero-based shadow form: a positive
integral coefficient vector `a : Fin k → ℕ` with trace
`τ = ∑ j, a j`, slope `κ = k * τ + 1`, and anti-recurrence term
`∑ j, a j * B (k * n + j)` formed from a complementary sequence
`B`.  Proved here are only elementary shadows: trace/slope
arithmetic, term bounds from two-sided bounds on `B`, the resulting
discrepancy window, strict increase of the term sequence when `B`
is strictly monotone, complement counting below `N`, finite-range
and pattern-counting shadows for a bounded discrepancy, and the
first terms for `(1,1)`.  The posed target is untouched: no
complementary pair is constructed, no existence or uniqueness is
proved, and no automaton for the discrepancy is produced.
-/

namespace AntiRecurrenceSubcases

variable {k t τ : ℕ} {a : Fin k → ℕ} {B : ℕ → ℕ}

/-- Trace of the coefficient vector. -/
def trace (a : Fin k → ℕ) : ℕ := ∑ j, a j

/-- Slope `κ = k * τ + 1` of the linear progression. -/
def slope (a : Fin k → ℕ) : ℕ := k * trace a + 1

/-- Zero-based anti-recurrence term shadow:
`∑ j, a j * B (k * n + j)`. -/
def term (a : Fin k → ℕ) (B : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j, a j * B (k * n + j.val)

/-- Positive coefficients force the trace to be at least the
dimension. -/
theorem le_trace (ha : ∀ j, 1 ≤ a j) : k ≤ trace a := by
  unfold trace
  calc k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j, a j := Finset.sum_le_sum fun j _ => ha j

/-- The slope exceeds `k * τ`, and is positive. -/
theorem slope_gt : k * trace a < slope a ∧ 0 < slope a := by
  unfold slope; omega

/-- With at least one coefficient, the slope exceeds the trace. -/
theorem trace_lt_slope (hk : 1 ≤ k) : trace a < slope a := by
  unfold slope
  nlinarith [Nat.zero_le (trace a)]

/-- A strictly monotone sequence grows at least by its index. -/
theorem le_of_strictMono (hB : StrictMono B) (n : ℕ) :
    B 0 + n ≤ B n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hlt : B n < B (n + 1) := hB (Nat.lt_succ_self n)
      omega

/-- Lower term bound from `B m ≥ m + 1`. -/
theorem term_ge (hB : ∀ m, m + 1 ≤ B m) (n : ℕ) :
    trace a * (k * n + 1) ≤ term a B n := by
  unfold term trace
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  have := hB (k * n + j.val)
  omega

/-- Upper term bound from `B m ≤ m + t`. -/
theorem term_le (hB : ∀ m, B m ≤ m + t) (n : ℕ) :
    term a B n ≤ trace a * (k * n + k + t) := by
  unfold term trace
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  have h1 := hB (k * n + j.val)
  have h2 : j.val ≤ k := Nat.le_of_lt j.isLt
  omega

/-- Discrepancy window, upper side: the term overshoots the linear
progression `κ * (n + 1)` by at most `τ * t`. -/
theorem term_le_slope_add (hB : ∀ m, B m ≤ m + t) (n : ℕ) :
    term a B n ≤ slope a * (n + 1) + trace a * t := by
  have h := term_le (a := a) (B := B) hB n
  unfold slope
  nlinarith [h]

/-- Discrepancy window, lower side: the linear progression
overshoots the term by at most `k * τ + n + 1`. -/
theorem slope_le_term_add (hB : ∀ m, m + 1 ≤ B m) (n : ℕ) :
    slope a * (n + 1) ≤ term a B n + (k * trace a + n + 1) := by
  have h := term_ge (a := a) (B := B) hB n
  unfold slope
  nlinarith [h]

/-- The term sequence is strictly increasing when `B` is strictly
monotone and every coefficient is positive. -/
theorem term_lt_succ (hB : StrictMono B) (ha : ∀ j, 1 ≤ a j)
    (hk : 0 < k) (n : ℕ) : term a B n < term a B (n + 1) := by
  unfold term
  apply Finset.sum_lt_sum
  · intro j _
    apply Nat.mul_le_mul_left
    apply hB.monotone
    have : k * n ≤ k * (n + 1) := Nat.mul_le_mul_left k (Nat.le_succ n)
    omega
  · refine ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩
    have hlt : B (k * n + (⟨0, hk⟩ : Fin k).val) <
        B (k * (n + 1) + (⟨0, hk⟩ : Fin k).val) := by
      apply hB
      simp
      have : k * n < k * (n + 1) := by
        rw [Nat.mul_succ]
        omega
      omega
    have hpos : 0 < a ⟨0, hk⟩ := ha ⟨0, hk⟩
    nlinarith [hlt, hpos, Nat.mul_le_mul_left (a ⟨0, hk⟩)
      (Nat.le_of_lt hlt)]

/-- Complement counting: if `SA` and `SB` are complementary below
`N`, their counts below `N` add to `N`. -/
theorem card_add_card_of_compl (SA SB : Finset ℕ) (N : ℕ)
    (h : ∀ x, x < N → (x ∈ SA ↔ x ∉ SB)) :
    ((Finset.range N).filter (· ∈ SA)).card +
      ((Finset.range N).filter (· ∈ SB)).card = N := by
  have hfilter : (Finset.range N).filter (· ∈ SB) =
      (Finset.range N).filter (· ∉ SA) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨hx, fun hxA => (h x hx).mp hxA hxB⟩
    · rintro ⟨hx, hxA⟩
      exact ⟨hx, by
        by_contra hxB
        exact hxA ((h x hx).mpr hxB)⟩
  rw [hfilter, Finset.card_filter_add_card_filter_not,
    Finset.card_range]

/-- A bounded discrepancy takes only finitely many values. -/
theorem finite_range_of_bounded (d : ℕ → ℤ) (D : ℤ)
    (hd : ∀ n, d n ∈ Finset.Icc (-D) D) :
    (Set.range d).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-D) D))
  rintro _ ⟨n, rfl⟩
  exact hd n

/-- Pattern-counting shadow: length-`L` patterns over an
`m`-letter alphabet number `m ^ L`. -/
theorem card_patterns (L m : ℕ) :
    Fintype.card (Fin L → Fin m) = m ^ L := by
  simp

/-- Automaticity scale shadow: base-`τ` blocks grow past any fixed
length when `τ ≥ 2`. -/
theorem lt_pow_of_two_le (hτ : 2 ≤ τ) (e : ℕ) : e < τ ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      have h1 : τ ^ e ≥ 1 := Nat.one_le_pow e τ (by omega)
      calc e + 1 ≤ τ ^ e := ih
        _ < τ ^ e + τ ^ e := by omega
        _ ≤ τ * τ ^ e := by nlinarith [h1]
        _ = τ ^ (e + 1) := by rw [pow_succ']

/-- First terms for `(1,1)`: with `B = 1, 2, 4, 5, 6, 7, …` the
terms are `3, 9, 13`. -/
theorem example_one_one :
    let B : ℕ → ℕ := fun m => [1, 2, 4, 5, 6, 7, 8, 10].getD m 0
    term (fun _ : Fin 2 => 1) B 0 = 3 ∧
      term (fun _ : Fin 2 => 1) B 1 = 9 ∧
      term (fun _ : Fin 2 => 1) B 2 = 13 := by
  decide +kernel

/-- Combined subcase statement. -/
theorem main_subcase (ha : ∀ j, 1 ≤ a j) (hk : 1 ≤ k)
    (hB : StrictMono B) (hB0 : 1 ≤ B 0) (n : ℕ) :
    k ≤ trace a ∧ trace a < slope a ∧
      trace a * (k * n + 1) ≤ term a B n ∧
      term a B n < term a B (n + 1) := by
  refine ⟨le_trace ha, trace_lt_slope hk, ?_, term_lt_succ hB ha hk n⟩
  apply term_ge
  intro m
  have := le_of_strictMono hB m
  omega

end AntiRecurrenceSubcases

#print axioms AntiRecurrenceSubcases.le_trace
#print axioms AntiRecurrenceSubcases.slope_gt
#print axioms AntiRecurrenceSubcases.trace_lt_slope
#print axioms AntiRecurrenceSubcases.le_of_strictMono
#print axioms AntiRecurrenceSubcases.term_ge
#print axioms AntiRecurrenceSubcases.term_le
#print axioms AntiRecurrenceSubcases.term_le_slope_add
#print axioms AntiRecurrenceSubcases.slope_le_term_add
#print axioms AntiRecurrenceSubcases.term_lt_succ
#print axioms AntiRecurrenceSubcases.card_add_card_of_compl
#print axioms AntiRecurrenceSubcases.finite_range_of_bounded
#print axioms AntiRecurrenceSubcases.card_patterns
#print axioms AntiRecurrenceSubcases.lt_pow_of_two_le
#print axioms AntiRecurrenceSubcases.example_one_one
#print axioms AntiRecurrenceSubcases.main_subcase
