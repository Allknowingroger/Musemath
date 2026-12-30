import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Self-avoiding walk one-step ratio subcases (explicitly non-progress)

Own explicit definitions for the Left to Solve chemistry problem
`saw-one-step-ratio-limit`.  These are elementary subcases only:
lattice steps and walks on `ℤ³`, parity and displacement bounds,
translation invariance, and abstract count-sequence facts
(submultiplicativity, ratio products, the two-step/one-step limit
relation, and exact enumerated small counts).  They do not prove
that `c_{n+1} / c_n` converges in three dimensions (catalogue
known: `c_{n+2} / c_n → μ²` in every dimension `d ≥ 2`, Kesten
1963; the one-step limit is proved for `d ≥ 5`, posted unrefereed
for `d = 2` in December 2026, and unproved for `d = 3, 4`).
-/

namespace SawSubcases

/-- Points of the cubic lattice. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- Manhattan distance on the cubic lattice. -/
def manh (p q : Pt) : ℤ :=
  |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|

/-- A lattice step: Manhattan distance exactly one. -/
def step (p q : Pt) : Prop := manh p q = 1

/-- Walks as lists of lattice points with adjacent steps. -/
inductive IsWalk : List Pt → Prop
  | nil : IsWalk []
  | single (p : Pt) : IsWalk [p]
  | cons {p q : Pt} {l : List Pt} :
      step p q → IsWalk (q :: l) → IsWalk (p :: q :: l)

/-- A self-avoiding walk: a walk visiting no point twice. -/
def IsSaw (l : List Pt) : Prop := IsWalk l ∧ l.Nodup

theorem manh_self (p : Pt) : manh p p = 0 := by
  simp [manh]

theorem manh_nonneg (p q : Pt) : 0 ≤ manh p q := by
  unfold manh
  positivity

theorem manh_symm (p q : Pt) : manh p q = manh q p := by
  unfold manh
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2.1 q.2.1,
    abs_sub_comm p.2.2 q.2.2]

theorem manh_triangle (p q r : Pt) :
    manh p r ≤ manh p q + manh q r := by
  unfold manh
  have h1 := abs_add_le (p.1 - q.1) (q.1 - r.1)
  have h2 := abs_add_le (p.2.1 - q.2.1) (q.2.1 - r.2.1)
  have h3 := abs_add_le (p.2.2 - q.2.2) (q.2.2 - r.2.2)
  have e1 : p.1 - q.1 + (q.1 - r.1) = p.1 - r.1 := by ring
  have e2 : p.2.1 - q.2.1 + (q.2.1 - r.2.1) = p.2.1 - r.2.1 := by ring
  have e3 : p.2.2 - q.2.2 + (q.2.2 - r.2.2) = p.2.2 - r.2.2 := by ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  linarith

theorem step_symm {p q : Pt} (h : step p q) : step q p := by
  unfold step at h ⊢
  rw [manh_symm]; exact h

theorem not_step_self (p : Pt) : ¬ step p p := by
  unfold step
  rw [manh_self]
  norm_num

/-- A step changes the coordinate sum by exactly one in absolute
value, so it flips the bipartition parity of the cubic lattice. -/
theorem step_sum_abs {p q : Pt} (h : step p q) :
    |(q.1 + q.2.1 + q.2.2) - (p.1 + p.2.1 + p.2.2)| = 1 := by
  unfold step manh at h
  have key : |(p.1 - q.1) + (p.2.1 - q.2.1) + (p.2.2 - q.2.2)| = 1 := by
    have ha1 := le_abs_self (p.1 - q.1)
    have ha2 := neg_le_abs (p.1 - q.1)
    have hb1 := le_abs_self (p.2.1 - q.2.1)
    have hb2 := neg_le_abs (p.2.1 - q.2.1)
    have hc1 := le_abs_self (p.2.2 - q.2.2)
    have hc2 := neg_le_abs (p.2.2 - q.2.2)
    have hs1 := le_abs_self ((p.1 - q.1) + (p.2.1 - q.2.1) + (p.2.2 - q.2.2))
    have hs2 := neg_le_abs ((p.1 - q.1) + (p.2.1 - q.2.1) + (p.2.2 - q.2.2))
    rcases abs_choice (p.1 - q.1) with h1 | h1 <;>
      rcases abs_choice (p.2.1 - q.2.1) with h2 | h2 <;>
      rcases abs_choice (p.2.2 - q.2.2) with h3 | h3 <;>
      rcases abs_choice ((p.1 - q.1) + (p.2.1 - q.2.1) + (p.2.2 - q.2.2))
        with h4 | h4 <;>
      simp only [h1, h2, h3] at h ha1 ha2 hb1 hb2 hc1 hc2 <;>
      simp only [h4] at hs1 hs2 <;> rw [h4] <;> omega
  have heq : (q.1 + q.2.1 + q.2.2) - (p.1 + p.2.1 + p.2.2)
      = -((p.1 - q.1) + (p.2.1 - q.2.1) + (p.2.2 - q.2.2)) := by ring
  rw [heq, abs_neg]
  exact key

/-- The origin has exactly six lattice neighbours. -/
theorem neighbours_origin :
    (Finset.filter (fun q : Pt => manh (0, 0, 0) q = 1)
      (Finset.product (Finset.Icc (-1) 1)
        (Finset.product (Finset.Icc (-1) 1) (Finset.Icc (-1) 1)))).card
      = 6 := by
  decide

/-- Displacement along a walk is at most its number of steps. -/
theorem walk_displacement {p q : Pt} {l : List Pt}
    (h : IsWalk (p :: l)) (hl : (p :: l).getLast? = some q) :
    manh p q ≤ l.length := by
  induction l generalizing p with
  | nil =>
      simp at hl
      subst hl
      simp [manh_self]
  | cons a l ih =>
      cases h with
      | cons hstep hwalk =>
          have hlast : (a :: l).getLast? = some q := by
            simpa using hl
          have hle := ih hwalk hlast
          have htri := manh_triangle p a q
          unfold step at hstep
          simp only [List.length_cons]
          omega

/-- Translating every point of a walk by a fixed vector gives a
walk; self-avoidance is preserved. -/
theorem walk_translate {t : Pt} {l : List Pt} (h : IsWalk l) :
    IsWalk (l.map (fun p => (p.1 + t.1, p.2.1 + t.2.1, p.2.2 + t.2.2))) := by
  induction h with
  | nil => exact IsWalk.nil
  | single p => exact IsWalk.single _
  | cons hstep _ ih =>
      apply IsWalk.cons _ ih
      unfold step manh at hstep ⊢
      simp only [add_sub_add_right_eq_sub]
      exact hstep

/-- Translation preserves self-avoidance. -/
theorem saw_translate {t : Pt} {l : List Pt} (h : IsSaw l) :
    IsSaw (l.map (fun p => (p.1 + t.1, p.2.1 + t.2.1, p.2.2 + t.2.2))) := by
  refine ⟨walk_translate h.1, ?_⟩
  apply List.Nodup.map _ h.2
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have e1 : a.1 = b.1 := by linarith
  have e2 : a.2.1 = b.2.1 := by linarith
  have e3 : a.2.2 = b.2.2 := by linarith
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- A self-avoiding walk never immediately backtracks. -/
theorem saw_no_backtrack {p q : Pt} {l : List Pt}
    (h : IsSaw (p :: q :: p :: l)) : False := by
  have hnd := h.2
  rw [List.nodup_cons] at hnd
  exact hnd.1 (by simp)

/-- Abstract SAW count sequence: positive and submultiplicative
(concatenating two self-avoiding walks need not be self-avoiding,
so `c (m+n) ≤ c m * c n`). -/
structure CountSeq where
  c : ℕ → ℝ
  pos : ∀ n, 0 < c n
  zero_eq_one : c 0 = 1
  submult : ∀ m n, c (m + n) ≤ c m * c n

namespace CountSeq

variable (s : CountSeq)

/-- Submultiplicativity iterated: `c (k*n) ≤ c n ^ k`
(the Fekete shadow). -/
theorem c_mul_le_pow (n k : ℕ) : s.c (k * n) ≤ s.c n ^ k := by
  induction k with
  | zero =>
      simp only [zero_mul, pow_zero, s.zero_eq_one, le_refl]
  | succ k ih =>
      have hsplit : (k + 1) * n = k * n + n := by ring
      rw [hsplit, pow_succ]
      calc s.c (k * n + n) ≤ s.c (k * n) * s.c n := s.submult _ _
        _ ≤ s.c n ^ k * s.c n := by
            apply mul_le_mul_of_nonneg_right ih (le_of_lt (s.pos n))

/-- In particular `c n ≤ c 1 ^ n`: at most exponential growth. -/
theorem c_le_pow_one (n : ℕ) : s.c n ≤ s.c 1 ^ n := by
  have h := s.c_mul_le_pow 1 n
  simpa using h

/-- Log-counts are subadditive. -/
theorem log_subadditive (m n : ℕ) :
    Real.log (s.c (m + n)) ≤ Real.log (s.c m) + Real.log (s.c n) := by
  rw [← Real.log_mul (ne_of_gt (s.pos m)) (ne_of_gt (s.pos n))]
  exact Real.log_le_log (s.pos _) (s.submult m n)

/-- Consecutive one-step ratios multiply to the two-step ratio. -/
theorem ratio_mul_ratio (n : ℕ) :
    (s.c (n + 1) / s.c n) * (s.c (n + 2) / s.c (n + 1))
      = s.c (n + 2) / s.c n := by
  have h1 : s.c n ≠ 0 := ne_of_gt (s.pos n)
  have h2 : s.c (n + 1) ≠ 0 := ne_of_gt (s.pos (n + 1))
  field_simp

/-- The smaller of two consecutive ratios is at most the square
root of the two-step ratio, and the larger is at least it: the
one-step ratio oscillates around `μ` whenever the two-step ratio
tends to `μ²`. -/
theorem min_ratio_le_sqrt (n : ℕ) :
    min (s.c (n + 1) / s.c n) (s.c (n + 2) / s.c (n + 1))
      ≤ Real.sqrt (s.c (n + 2) / s.c n) := by
  rw [← s.ratio_mul_ratio n]
  set a := s.c (n + 1) / s.c n with ha
  set b := s.c (n + 2) / s.c (n + 1) with hb
  have ha' : 0 ≤ a := div_nonneg (le_of_lt (s.pos _)) (le_of_lt (s.pos _))
  have hb' : 0 ≤ b := div_nonneg (le_of_lt (s.pos _)) (le_of_lt (s.pos _))
  have hmin : min a b * min a b ≤ a * b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have h := Real.sqrt_le_sqrt hmin
  rwa [Real.sqrt_mul_self (le_min ha' hb')] at h

theorem sqrt_le_max_ratio (n : ℕ) :
    Real.sqrt (s.c (n + 2) / s.c n)
      ≤ max (s.c (n + 1) / s.c n) (s.c (n + 2) / s.c (n + 1)) := by
  rw [← s.ratio_mul_ratio n]
  set a := s.c (n + 1) / s.c n with ha
  set b := s.c (n + 2) / s.c (n + 1) with hb
  have ha' : 0 ≤ a := div_nonneg (le_of_lt (s.pos _)) (le_of_lt (s.pos _))
  have hb' : 0 ≤ b := div_nonneg (le_of_lt (s.pos _)) (le_of_lt (s.pos _))
  have hmax : a * b ≤ max a b * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have h := Real.sqrt_le_sqrt hmax
  rwa [Real.sqrt_mul_self (le_max_of_le_left ha')] at h

/-- Extension bound shadow: if every `n`-step walk has at most
five extensions (no immediate backtrack on the cubic lattice),
the one-step ratio is at most five. -/
theorem ratio_le_five_of_extension {n : ℕ}
    (h : s.c (n + 1) ≤ 5 * s.c n) : s.c (n + 1) / s.c n ≤ 5 := by
  rw [div_le_iff₀ (s.pos n)]
  linarith

theorem le_ratio_of_extension {n : ℕ} {a : ℝ}
    (h : a * s.c n ≤ s.c (n + 1)) : a ≤ s.c (n + 1) / s.c n := by
  rw [le_div_iff₀ (s.pos n)]
  linarith

/-- If the one-step ratio converges to `L` and the two-step ratio
converges to `μ²`, then `L² = μ²` (Kesten's two-step limit would
force the one-step limit's value, not its existence). -/
theorem sq_eq_of_tendsto {L μ : ℝ}
    (hr : Filter.Tendsto (fun n => s.c (n + 1) / s.c n)
      Filter.atTop (nhds L))
    (h2 : Filter.Tendsto (fun n => s.c (n + 2) / s.c n)
      Filter.atTop (nhds (μ ^ 2))) : L ^ 2 = μ ^ 2 := by
  have hshift : Filter.Tendsto (fun n => s.c (n + 1 + 1) / s.c (n + 1))
      Filter.atTop (nhds L) :=
    hr.comp (Filter.tendsto_add_atTop_nat 1)
  have hprod := hr.mul hshift
  have heq : (fun n => (s.c (n + 1) / s.c n)
        * (s.c (n + 1 + 1) / s.c (n + 1)))
      = (fun n => s.c (n + 2) / s.c n) := by
    funext n
    have h := s.ratio_mul_ratio n
    exact h
  rw [heq] at hprod
  have := tendsto_nhds_unique hprod h2
  rw [sq]
  exact this

end CountSeq

/-- Exact enumerated 3D counts (deep search, DFS): the ratios at
`n = 11, 12` bracket the connective-constant scale. -/
theorem exact_ratio_bounds :
    (474 : ℝ) / 100 < (198842742 : ℝ) / 41934150
      ∧ (198842742 : ℝ) / 41934150 < 475 / 100
      ∧ (474 : ℝ) / 100 < (943974510 : ℝ) / 198842742
      ∧ (943974510 : ℝ) / 198842742 < 475 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] <;> norm_num

/-- The exact two-step ratio `c 13 / c 11` lies between
`4.74²` and `4.75²`. -/
theorem exact_two_step_bounds :
    ((474 : ℝ) / 100) ^ 2 < 943974510 / 41934150
      ∧ 943974510 / 41934150 < ((475 : ℝ) / 100) ^ 2 := by
  norm_num

/-- Scale arithmetic: a connective constant in `(4.68, 4.69)`
squares into `(21.9, 22.0)`. -/
theorem scale_window {μ : ℝ} (h1 : 468 / 100 < μ) (h2 : μ < 469 / 100) :
    219 / 10 < μ ^ 2 ∧ μ ^ 2 < 22 := by
  constructor <;> nlinarith

theorem main_subcase (s : CountSeq) (n : ℕ) :
    s.c n ≤ s.c 1 ^ n
      ∧ min (s.c (n + 1) / s.c n) (s.c (n + 2) / s.c (n + 1))
          ≤ Real.sqrt (s.c (n + 2) / s.c n)
      ∧ Real.sqrt (s.c (n + 2) / s.c n)
          ≤ max (s.c (n + 1) / s.c n) (s.c (n + 2) / s.c (n + 1)) :=
  ⟨s.c_le_pow_one n, s.min_ratio_le_sqrt n, s.sqrt_le_max_ratio n⟩

#print axioms manh_self
#print axioms manh_symm
#print axioms manh_triangle
#print axioms step_symm
#print axioms not_step_self
#print axioms step_sum_abs
#print axioms neighbours_origin
#print axioms walk_displacement
#print axioms walk_translate
#print axioms saw_translate
#print axioms saw_no_backtrack
#print axioms CountSeq.c_mul_le_pow
#print axioms CountSeq.c_le_pow_one
#print axioms CountSeq.log_subadditive
#print axioms CountSeq.ratio_mul_ratio
#print axioms CountSeq.min_ratio_le_sqrt
#print axioms CountSeq.sqrt_le_max_ratio
#print axioms CountSeq.ratio_le_five_of_extension
#print axioms CountSeq.le_ratio_of_extension
#print axioms CountSeq.sq_eq_of_tendsto
#print axioms exact_ratio_bounds
#print axioms exact_two_step_bounds
#print axioms scale_window
#print axioms main_subcase


end SawSubcases
