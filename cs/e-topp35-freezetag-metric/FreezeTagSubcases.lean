import Mathlib.Tactic

/-!
Non-progress subcases for `e-topp35-freezetag-metric`, under own
explicit definitions.  The posed question -- an `o(log n)`
approximation for freeze-tag (minimum makespan to wake `n` robots
in a general metric, one initially awake) -- is untouched
(catalogue known: `O(log n)` greedy in any metric, `5/3`
inapproximability, `O(1)` in Euclidean/geometric settings).  No
approximation algorithm, ratio bound or lower bound is proved.
What is proved is only the elementary calculus around it: in a
wake-time relaxation (each robot has a parent that wakes it, wake
times respect travel distances, parent chains reach the source)
every robot's wake time is at least its distance from the source,
so the makespan is at least the radius and at least half the
diameter; a sequential parent chain wakes everyone within
`(n - 1) * D` when all mutual distances are at most `D`; the
number of awake robots at most doubles per round when each newly
woken robot is woken by a distinct previously awake robot, so
waking all `n` robots needs a number of rounds `k` with
`n ≤ 2 ^ k`; a nearest asleep robot exists; scaling a line
instance scales distances; and logarithmic scale arithmetic.
-/

namespace FreezeTagSubcases

open Finset

variable {α : Type*} [MetricSpace α] {n : ℕ} [NeZero n] (p : Fin n → α)

/-- Wake-time relaxation: robot `0` is awake at time `0`, every
other robot `i` is woken by its parent, so its wake time is at
least the parent's wake time plus the travel distance, and
parent chains reach the source.  This ignores the constraint
that one robot wakes others one at a time, so it is a relaxation
of any genuine schedule. -/
def WakeRelaxation (t : Fin n → ℝ) (parent : Fin n → Fin n) : Prop :=
  t 0 = 0 ∧
    (∀ i, i ≠ 0 → t (parent i) + dist (p (parent i)) (p i) ≤ t i) ∧
    ∀ i, ∃ k, k ≤ n ∧ parent^[k] i = 0

/-- In the relaxation, every wake time is at least the distance
from the source: travel along the parent chain. -/
theorem dist_le_wake {t : Fin n → ℝ} {parent : Fin n → Fin n}
    (h : WakeRelaxation p t parent) (i : Fin n) :
    dist (p 0) (p i) ≤ t i := by
  obtain ⟨ht0, hstep, hchain⟩ := h
  obtain ⟨k, -, hk⟩ := hchain i
  induction k generalizing i with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      rw [hk, ht0, dist_self]
  | succ k ih =>
      by_cases hi : i = 0
      · rw [hi, ht0, dist_self]
      · have hk' : parent^[k] (parent i) = 0 := by
          rw [Function.iterate_succ_apply] at hk
          exact hk
        have h1 := ih (parent i) hk'
        have h2 := hstep i hi
        calc dist (p 0) (p i)
            ≤ dist (p 0) (p (parent i)) + dist (p (parent i)) (p i) :=
              dist_triangle _ _ _
          _ ≤ t (parent i) + dist (p (parent i)) (p i) := by linarith
          _ ≤ t i := h2

/-- Some robot is farthest from the source. -/
theorem exists_farthest :
    ∃ i, ∀ j, dist (p 0) (p j) ≤ dist (p 0) (p i) := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => dist (p 0) (p i))
      ⟨0, Finset.mem_univ 0⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- Makespan lower bound: the radius.  Any wake-time relaxation
bounded by `T` has `T` at least every source distance. -/
theorem dist_le_of_wake_le {t : Fin n → ℝ} {parent : Fin n → Fin n}
    (h : WakeRelaxation p t parent) {T : ℝ} (hT : ∀ i, t i ≤ T)
    (i : Fin n) : dist (p 0) (p i) ≤ T :=
  le_trans (dist_le_wake p h i) (hT i)

/-- Makespan lower bound: half the diameter.  For any two robots,
their mutual distance is at most the sum of their wake times. -/
theorem dist_le_add_wake {t : Fin n → ℝ} {parent : Fin n → Fin n}
    (h : WakeRelaxation p t parent) (a b : Fin n) :
    dist (p a) (p b) ≤ t a + t b := by
  calc dist (p a) (p b)
      ≤ dist (p a) (p 0) + dist (p 0) (p b) := dist_triangle _ _ _
    _ = dist (p 0) (p a) + dist (p 0) (p b) := by rw [dist_comm (p a) (p 0)]
    _ ≤ t a + t b := by
        have ha := dist_le_wake p h a
        have hb := dist_le_wake p h b
        linarith

/-- Sequential upper bound shadow: if all mutual distances are at
most `D ≥ 0`, the parent chain `i ↦ i - 1` with wake times
`t i = i * D` is a wake-time relaxation bounded by `(n - 1) * D`. -/
theorem exists_sequential {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (p i) (p j) ≤ D) :
    ∃ t parent, WakeRelaxation p t parent ∧
      ∀ i, t i ≤ (n - 1 : ℕ) * D := by
  classical
  refine ⟨fun i => (i : ℕ) * D,
    fun i => if h : i = 0 then 0 else ⟨i - 1, by
      have := i.isLt; omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro i hi
    simp only [hi]
    have h1 : ((⟨i - 1, by have := i.isLt; omega⟩ : Fin n) : ℕ) = i - 1 := rfl
    have h2 : (i : ℕ) ≥ 1 := by
      rcases i with ⟨v, hv⟩
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hi rfl
      show (1 : ℕ) ≤ v
      omega
    have h3 := hdist ⟨i - 1, by have := i.isLt; omega⟩ i
    have h4 : ((i : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub h2]; simp
    rw [h4]
    have : ((i - 1 : ℕ) : ℝ) * D + dist (p ⟨i - 1, by have := i.isLt; omega⟩) (p i)
        ≤ ((i - 1 : ℕ) : ℝ) * D + D := by linarith
    refine le_trans this ?_
    rw [add_mul, one_mul]
  · intro i
    refine ⟨i, Nat.le_of_lt i.isLt, ?_⟩
    -- iterating the predecessor `i` times reaches `0`
    have key : ∀ k : ℕ, ∀ j : Fin n, k ≤ j →
        ((fun i => if h : i = 0 then (0 : Fin n) else
          ⟨i - 1, by have := i.isLt; omega⟩)^[k] j : ℕ) = j - k := by
      intro k
      induction k with
      | zero => intro j _; simp
      | succ k ih =>
          intro j hj
          rw [Function.iterate_succ_apply]
          have hj0 : j ≠ 0 := by
            intro h0; rw [h0] at hj; simp at hj
          have hval : ((fun q : Fin n => if h : q = 0 then (0 : Fin n) else
              ⟨q - 1, by have := q.isLt; omega⟩) j : ℕ) = j - 1 := by
            simp [hj0]
          rw [ih _ (by rw [hval]; omega), hval]
          omega
    have hval := key i i le_rfl
    simp only [Nat.sub_self] at hval
    exact Fin.eq_of_val_eq (by rw [hval]; rfl)
  · intro i
    have h1 : (i : ℕ) ≤ n - 1 := by have := i.isLt; omega
    have h2 : ((i : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right h2 hD

/-- Doubling: if each round's newly woken robots are woken by
distinct previously awake robots, the awake count at most
doubles per round. -/
theorem card_awake_le_two_pow (A : ℕ → Finset (Fin n))
    (h0 : A 0 = {0})
    (hstep : ∀ k, ∃ f : Fin n → Fin n,
      Set.InjOn f ↑(A (k + 1) \ A k) ∧ ∀ i ∈ A (k + 1) \ A k, f i ∈ A k)
    (k : ℕ) : (A k).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      obtain ⟨f, hinj, hmaps⟩ := hstep k
      have hdiff : (A (k + 1) \ A k).card ≤ (A k).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
      have hsplit : (A (k + 1)).card ≤ (A k).card + (A (k + 1) \ A k).card := by
        have hsub : A (k + 1) ⊆ A k ∪ (A (k + 1) \ A k) := by
          intro x hx
          by_cases hxA : x ∈ A k
          · exact Finset.mem_union_left _ hxA
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        calc (A (k + 1)).card ≤ (A k ∪ (A (k + 1) \ A k)).card :=
              Finset.card_le_card hsub
          _ ≤ (A k).card + (A (k + 1) \ A k).card := Finset.card_union_le _ _
      calc (A (k + 1)).card ≤ (A k).card + (A k).card := by omega
        _ ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Corollary: waking all `n` robots takes a number of rounds
`k` with `n ≤ 2 ^ k` -- the logarithmic shadow. -/
theorem n_le_two_pow_of_awake (A : ℕ → Finset (Fin n))
    (h0 : A 0 = {0})
    (hstep : ∀ k, ∃ f : Fin n → Fin n,
      Set.InjOn f ↑(A (k + 1) \ A k) ∧ ∀ i ∈ A (k + 1) \ A k, f i ∈ A k)
    {k : ℕ} (hk : A k = Finset.univ) : n ≤ 2 ^ k := by
  have h := card_awake_le_two_pow A h0 hstep k
  rw [hk, Finset.card_univ, Fintype.card_fin] at h
  exact h

omit [NeZero n] in
/-- A nearest asleep robot to any point exists. -/
theorem exists_nearest {S : Finset (Fin n)} (hS : S.Nonempty) (x : α) :
    ∃ i ∈ S, ∀ j ∈ S, dist x (p i) ≤ dist x (p j) := by
  obtain ⟨i, hiS, hi⟩ := Finset.exists_min_image S (fun i => dist x (p i)) hS
  exact ⟨i, hiS, hi⟩

/-- Scaling a line instance scales all distances. -/
theorem dist_smul_line (c x y : ℝ) :
    dist (c * x) (c * y) = |c| * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]

/-- Approximation ratios chain multiplicatively. -/
theorem approx_chain {alg mid opt a b : ℝ} (ha : 0 ≤ a)
    (h1 : alg ≤ a * mid) (h2 : mid ≤ b * opt) :
    alg ≤ a * b * opt := by
  calc alg ≤ a * mid := h1
    _ ≤ a * (b * opt) := mul_le_mul_of_nonneg_left h2 ha
    _ = a * b * opt := by ring

/-- Scale arithmetic: `k + 1 ≤ 2 ^ k`, and `k ^ 2 ≤ 2 ^ k` for
`k ≥ 4` -- polynomial factors are eventually below the doubling
scale, the arithmetic shadow of `o(log n)` versus `log n`. -/
theorem scale_window (k : ℕ) : k + 1 ≤ 2 ^ k ∧ (4 ≤ k → k ^ 2 ≤ 2 ^ k) := by
  constructor
  · exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  · intro hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
          _ ≤ 2 * 2 ^ m := by omega
          _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

theorem main_subcase :
    (∀ t parent, WakeRelaxation p t parent → ∀ i, dist (p 0) (p i) ≤ t i) ∧
    (∀ A : ℕ → Finset (Fin n), A 0 = {0} →
      (∀ k, ∃ f : Fin n → Fin n, Set.InjOn f ↑(A (k + 1) \ A k) ∧
        ∀ i ∈ A (k + 1) \ A k, f i ∈ A k) →
      ∀ k, (A k).card ≤ 2 ^ k) :=
  ⟨fun _t _parent h => dist_le_wake p h,
   fun A h0 hstep => card_awake_le_two_pow A h0 hstep⟩

#print axioms dist_le_wake
#print axioms exists_farthest
#print axioms dist_le_of_wake_le
#print axioms dist_le_add_wake
#print axioms exists_sequential
#print axioms card_awake_le_two_pow
#print axioms n_le_two_pow_of_awake
#print axioms exists_nearest
#print axioms dist_smul_line
#print axioms approx_chain
#print axioms scale_window
#print axioms main_subcase

end FreezeTagSubcases
