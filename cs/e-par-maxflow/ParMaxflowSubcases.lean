import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `e-par-maxflow`, under own explicit
definitions.  The posed question -- parallel exact maximum flow
with almost-linear work and `m ^ o(1)` depth (catalogue known:
`Õ(mn)` work and `Õ(m)` depth strongly polynomial; near-linear
work only for dense graphs with about `√n` depth) -- is
untouched.  What is proved here is only the elementary calculus
around it: skew-symmetric flows vanish on the diagonal, the
value leaving the source equals the value entering the sink,
weak duality (every flow value is at most every `s`-`t` cut
capacity), the zero flow is feasible for nonnegative capacities,
flows add and scale, residual capacities are nonnegative and
pair up to the two directed capacities, cut capacities are
nonnegative, and the work-depth (Brent) arithmetic shadow.
-/

namespace ParMaxflowSubcases

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {c f g : V → V → ℝ} {s t : V}

/-- A skew-symmetric `s`-`t` flow respecting capacities `c`, with
conservation at every vertex other than `s` and `t`. -/
def IsFlow (c f : V → V → ℝ) (s t : V) : Prop :=
  (∀ u v, f u v ≤ c u v) ∧ (∀ u v, f u v = -f v u) ∧
    (∀ u, u ≠ s → u ≠ t → ∑ v, f u v = 0)

/-- The value of a flow: net flow out of the source. -/
def value (f : V → V → ℝ) (s : V) : ℝ := ∑ v, f s v

/-- The capacity of the cut `(S, Sᶜ)`. -/
def cutCap (c : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v

/-- Residual capacity of the directed pair `(u, v)`. -/
def residual (c f : V → V → ℝ) (u v : V) : ℝ := c u v - f u v

omit [DecidableEq V] in
theorem flow_self (hf : IsFlow c f s t) (u : V) : f u u = 0 := by
  have h := hf.2.1 u u
  linarith

omit [DecidableEq V] in
theorem total_eq_zero (hf : IsFlow c f s t) :
    ∑ u, ∑ v, f u v = 0 := by
  have h : (∑ u, ∑ v, f u v) = -∑ u, ∑ v, f u v := by
    calc (∑ u, ∑ v, f u v) = ∑ u, ∑ v, -f v u := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          exact hf.2.1 u v
      _ = -∑ u, ∑ v, f v u := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_neg_distrib _
      _ = -∑ u, ∑ v, f u v := by rw [Finset.sum_comm]
  linarith

theorem value_eq_inflow (hf : IsFlow c f s t) (hst : s ≠ t) :
    value f s = ∑ v, f v t := by
  have htot := total_eq_zero hf
  have h1 : (∑ u, ∑ v, f u v)
      = (∑ v, f s v) + ∑ u ∈ Finset.univ.erase s, ∑ v, f u v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
  have ht : t ∈ Finset.univ.erase s := by
    simp [Finset.mem_erase, Ne.symm hst]
  have h2 : (∑ u ∈ Finset.univ.erase s, ∑ v, f u v)
      = (∑ v, f t v) +
        ∑ u ∈ (Finset.univ.erase s).erase t, ∑ v, f u v :=
    (Finset.add_sum_erase _ _ ht).symm
  have h3 : (∑ u ∈ (Finset.univ.erase s).erase t, ∑ v, f u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
    exact hf.2.2 u hu.2 hu.1
  have h4 : (∑ v, f v t) = -∑ v, f t v := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact hf.2.1 v t
  unfold value
  linarith

theorem sum_S_eq_value (hf : IsFlow c f s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    (∑ u ∈ S, ∑ v, f u v) = value f s := by
  rw [← Finset.add_sum_erase S (fun u => ∑ v, f u v) hs]
  have h0 : (∑ u ∈ S.erase s, ∑ v, f u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    simp only [Finset.mem_erase] at hu
    exact hf.2.2 u hu.1 (fun h => ht (h ▸ hu.2))
  rw [h0, add_zero]
  rfl

theorem weak_duality (hf : IsFlow c f s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    value f s ≤ cutCap c S := by
  have hsplit : (∑ u ∈ S, ∑ v, f u v)
      = (∑ u ∈ S, ∑ v ∈ S, f u v) + ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact (Finset.sum_add_sum_compl S (fun v => f u v)).symm
  have hzero : (∑ u ∈ S, ∑ v ∈ S, f u v) = 0 := by
    have h : (∑ u ∈ S, ∑ v ∈ S, f u v)
        = -∑ u ∈ S, ∑ v ∈ S, f u v := by
      calc (∑ u ∈ S, ∑ v ∈ S, f u v) = ∑ u ∈ S, ∑ v ∈ S, -f v u := by
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro v _
            exact hf.2.1 u v
        _ = -∑ u ∈ S, ∑ v ∈ S, f v u := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro u _
            exact Finset.sum_neg_distrib _
        _ = -∑ u ∈ S, ∑ v ∈ S, f u v := by rw [Finset.sum_comm]
    linarith
  have hle : (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) ≤ cutCap c S := by
    unfold cutCap
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    exact hf.1 u v
  rw [sum_S_eq_value hf hs ht] at hsplit
  linarith

omit [DecidableEq V] in
theorem value_le_source_cap (hf : IsFlow c f s t) :
    value f s ≤ ∑ v, c s v := by
  unfold value
  apply Finset.sum_le_sum
  intro v _
  exact hf.1 s v

omit [DecidableEq V] in
theorem zero_isFlow (hc : ∀ u v, 0 ≤ c u v) :
    IsFlow c 0 s t := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u _ _ => ?_⟩
  · simp [hc u v]
  · simp
  · simp

omit [DecidableEq V] in
theorem zero_value : value (0 : V → V → ℝ) s = 0 := by
  simp [value]

omit [DecidableEq V] in
theorem add_isFlow (hf : IsFlow c f s t) (hg : IsFlow c g s t) :
    IsFlow (c + c) (f + g) s t := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u hu1 hu2 => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hf.1 u v) (hg.1 u v)
  · simp only [Pi.add_apply, hf.2.1 u v, hg.2.1 u v, neg_add]
  · simp only [Pi.add_apply, Finset.sum_add_distrib,
      hf.2.2 u hu1 hu2, hg.2.2 u hu1 hu2, add_zero]

omit [DecidableEq V] in
theorem value_add : value (f + g) s = value f s + value g s := by
  simp [value, Pi.add_apply, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem smul_isFlow (hf : IsFlow c f s t) {a : ℝ} (ha : 0 ≤ a) :
    IsFlow (a • c) (a • f) s t := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u hu1 hu2 => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf.1 u v) ha
  · simp only [Pi.smul_apply, smul_eq_mul, hf.2.1 u v, mul_neg]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hf.2.2 u hu1 hu2, mul_zero]

omit [DecidableEq V] in
theorem value_smul (a : ℝ) : value (a • f) s = a * value f s := by
  simp [value, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [DecidableEq V] in
theorem residual_nonneg (hf : IsFlow c f s t) (u v : V) :
    0 ≤ residual c f u v := by
  unfold residual
  have := hf.1 u v
  linarith

omit [DecidableEq V] in
theorem residual_pair (hf : IsFlow c f s t) (u v : V) :
    residual c f u v + residual c f v u = c u v + c v u := by
  unfold residual
  have h := hf.2.1 u v
  linarith

theorem cutCap_nonneg (hc : ∀ u v, 0 ≤ c u v) (S : Finset V) :
    0 ≤ cutCap c S := by
  unfold cutCap
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  exact hc u v

/-- Brent shadow: parallel time is at least each of work over
processors and depth, and the scheduling bound is their sum. -/
theorem brent_shadow {W D p : ℝ} (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hp : 0 < p) :
    max (W / p) D ≤ W / p + D := by
  apply max_le
  · linarith [div_nonneg hW hp.le]
  · linarith [div_nonneg hW hp.le]

theorem scale_window (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem main_subcase (hf : IsFlow c f s t) (hst : s ≠ t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    value f s = ∑ v, f v t ∧ value f s ≤ cutCap c S ∧
      value f s ≤ ∑ v, c s v :=
  ⟨value_eq_inflow hf hst, weak_duality hf hs ht,
    value_le_source_cap hf⟩

#print axioms flow_self
#print axioms total_eq_zero
#print axioms value_eq_inflow
#print axioms sum_S_eq_value
#print axioms weak_duality
#print axioms value_le_source_cap
#print axioms zero_isFlow
#print axioms zero_value
#print axioms add_isFlow
#print axioms value_add
#print axioms smul_isFlow
#print axioms value_smul
#print axioms residual_nonneg
#print axioms residual_pair
#print axioms cutCap_nonneg
#print axioms brent_shadow
#print axioms scale_window
#print axioms main_subcase

end ParMaxflowSubcases
