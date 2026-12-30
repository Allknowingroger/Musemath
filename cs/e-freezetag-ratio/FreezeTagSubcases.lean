import Mathlib.Tactic

/-!
# e-freezetag-ratio — subcases (explicitly non-progress)

Stated problem (title): Euclidean freeze-tag wake-up ratio — one
initially awake robot at unit speed must wake all sleeping robots,
each newly awakened robot can help; what is the worst-case ratio of
an optimal strategy's makespan to the optimum (catalogue known:
upper `4.31`, lower `1 + 2√2 ≈ 3.828`)?  Own explicit definitions
below; not claimed as a proof of the posed target.  No wake-up
strategy, ratio upper bound, or lower-bound construction is
formalised; only elementary shadows: every valid parent schedule
needs time at least the source distance of each robot, awake counts
at most double per round, coincident points need no time, the line
chain schedule is tight against the distance bound, and the
arithmetic of the known lower-bound constant.

Disclosure: the all-of-GitHub exact search returned one exact-ID
open review issue whose title claims an improved ratio via a
certificate.  Only that title was seen; no body was read and nothing
from it is used here.

Genuine attempt (side probe, freeze123_search.py, not formalised):
greedy nearest-asleep assignment in the unit square had makespan /
max-source-distance mean `1.186 / 1.187 / 1.116 / 1.065` at
`n = 10 / 20 / 40 / 80` (max `1.670`); one-sided line points were
tight against the distance bound; points on a unit circle around
the source took greedy time `3.431–3.904` for `n = 8–64` against
distance bound `1`, showing the doubling/geometry gap; two far
clusters were essentially tight.  No strategy with a proved ratio
and no lower-bound family was found.
-/

namespace FreezeTag

variable {α : Type*} [MetricSpace α] {n : ℕ}

/-- A parent schedule: source `s` awake at time `0`; every other
robot `i` is woken by `par i` of strictly smaller rank, travelling
at speed at most one from the parent's position. -/
def ValidSchedule (p : Fin n → α) (s : Fin n) (t : Fin n → ℝ)
    (par : Fin n → Fin n) (rank : Fin n → ℕ) : Prop :=
  t s = 0 ∧ ∀ i, i ≠ s →
    rank (par i) < rank i ∧ dist (p i) (p (par i)) ≤ t i - t (par i)

/-- Rank zero forces the source. -/
theorem eq_source_of_rank_eq_zero {p : Fin n → α} {s : Fin n}
    {t : Fin n → ℝ} {par : Fin n → Fin n} {rank : Fin n → ℕ}
    (h : ValidSchedule p s t par rank) {i : Fin n} (hi : rank i = 0) :
    i = s := by
  by_contra hne
  have := (h.2 i hne).1
  omega

/-- Every robot's wake time is at least its distance from the
source: travel along the parent chain and the triangle inequality. -/
theorem dist_source_le {p : Fin n → α} {s : Fin n} {t : Fin n → ℝ}
    {par : Fin n → Fin n} {rank : Fin n → ℕ}
    (h : ValidSchedule p s t par rank) (i : Fin n) :
    dist (p s) (p i) ≤ t i := by
  have key : ∀ k : ℕ, ∀ i : Fin n, rank i = k →
      dist (p s) (p i) ≤ t i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      by_cases his : i = s
      · subst his
        simp [h.1]
      · obtain ⟨hrank, hstep⟩ := h.2 i his
        have hpar := ih (rank (par i)) (by omega) (par i) rfl
        calc dist (p s) (p i)
            ≤ dist (p s) (p (par i)) + dist (p (par i)) (p i) :=
              dist_triangle _ _ _
          _ ≤ t (par i) + (t i - t (par i)) := by
              gcongr
              rwa [dist_comm]
          _ = t i := by ring
  exact key (rank i) i rfl

/-- Wake times are nonnegative. -/
theorem t_nonneg {p : Fin n → α} {s : Fin n} {t : Fin n → ℝ}
    {par : Fin n → Fin n} {rank : Fin n → ℕ}
    (h : ValidSchedule p s t par rank) (i : Fin n) : 0 ≤ t i :=
  le_trans dist_nonneg (dist_source_le h i)

/-- A makespan bound must dominate every source distance. -/
theorem dist_source_le_of_makespan {p : Fin n → α} {s : Fin n}
    {t : Fin n → ℝ} {par : Fin n → Fin n} {rank : Fin n → ℕ}
    {T : ℝ} (h : ValidSchedule p s t par rank)
    (hT : ∀ i, t i ≤ T) (i : Fin n) : dist (p s) (p i) ≤ T :=
  le_trans (dist_source_le h i) (hT i)

/-- A robot at positive distance from its parent wakes strictly
later than the parent. -/
theorem parent_time_lt {p : Fin n → α} {s : Fin n} {t : Fin n → ℝ}
    {par : Fin n → Fin n} {rank : Fin n → ℕ}
    (h : ValidSchedule p s t par rank) {i : Fin n} (his : i ≠ s)
    (hpos : 0 < dist (p i) (p (par i))) : t (par i) < t i := by
  have hstep := (h.2 i his).2
  linarith

/-- Coincident points need no time: the constant-zero schedule with
every parent the source is valid. -/
theorem validSchedule_coincident {p : Fin n → α} (s : Fin n)
    (hp : ∀ i, p i = p s) :
    ValidSchedule p s (fun _ => 0) (fun _ => s)
      (fun i => if i = s then 0 else 1) := by
  constructor
  · rfl
  · intro i his
    constructor
    · simp [his]
    · simp [hp i]

/-- Awake counts at most double per round: if `f` counts awake
robots after each round and each round at most doubles it, then
`f k ≤ 2^k * f 0`. -/
theorem awake_le_pow_mul {f : ℕ → ℕ}
    (hdouble : ∀ k, f (k + 1) ≤ 2 * f k) (k : ℕ) :
    f k ≤ 2 ^ k * f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc f (k + 1) ≤ 2 * f k := hdouble k
      _ ≤ 2 * (2 ^ k * f 0) := by exact Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * f 0 := by ring

/-- Starting from one awake robot, waking `n` robots needs a round
count `k` with `n ≤ 2^k`. -/
theorem le_pow_of_awake {f : ℕ → ℕ} (h0 : f 0 = 1)
    (hdouble : ∀ k, f (k + 1) ≤ 2 * f k) {k m : ℕ}
    (hm : m ≤ f k) : m ≤ 2 ^ k := by
  have := awake_le_pow_mul hdouble k
  rw [h0, mul_one] at this
  exact le_trans hm this

/-- The one-sided line chain is tight: points at positions
`0, 1, 2, …` have source distance exactly `i`, so no schedule
beats wake time `i` for point `i`, and the step distance is `1`. -/
theorem line_dist_source (i : ℕ) :
    dist (0 : ℝ) (i : ℝ) = i := by
  rw [Real.dist_eq]
  simp

theorem line_step_dist {i : ℕ} (hi : 1 ≤ i) :
    dist (i : ℝ) ((i - 1 : ℕ) : ℝ) = 1 := by
  rw [Real.dist_eq]
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi]
    simp
  rw [hcast]
  have : (i : ℝ) - ((i : ℝ) - 1) = 1 := by ring
  rw [this]
  norm_num

/-- Arithmetic of the known lower-bound constant `1 + 2√2`. -/
theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2 < 1.415 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith [sq_nonneg (Real.sqrt 2 - 1.414),
    sq_nonneg (Real.sqrt 2 - 1.415)]

theorem lower_constant_bounds :
    (3.828 : ℝ) < 1 + 2 * Real.sqrt 2 ∧
      1 + 2 * Real.sqrt 2 < 3.830 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  constructor <;> linarith

/-- The catalogue gap between the known upper constant `4.31` and
the lower constant `1 + 2√2` is between `0.480` and `0.482`. -/
theorem catalogue_gap_bounds :
    (0.480 : ℝ) < 4.31 - (1 + 2 * Real.sqrt 2) ∧
      4.31 - (1 + 2 * Real.sqrt 2) < 0.482 := by
  obtain ⟨h1, h2⟩ := lower_constant_bounds
  constructor <;> linarith

/-- Combined subcase statement. -/
theorem main_subcase {p : Fin n → α} {s : Fin n} {t : Fin n → ℝ}
    {par : Fin n → Fin n} {rank : Fin n → ℕ}
    (h : ValidSchedule p s t par rank) :
    (∀ i, dist (p s) (p i) ≤ t i) ∧
      (3.828 : ℝ) < 1 + 2 * Real.sqrt 2 ∧
      1 + 2 * Real.sqrt 2 < 3.830 :=
  ⟨dist_source_le h, lower_constant_bounds.1, lower_constant_bounds.2⟩

#print axioms eq_source_of_rank_eq_zero
#print axioms dist_source_le
#print axioms t_nonneg
#print axioms dist_source_le_of_makespan
#print axioms parent_time_lt
#print axioms validSchedule_coincident
#print axioms awake_le_pow_mul
#print axioms le_pow_of_awake
#print axioms line_dist_source
#print axioms line_step_dist
#print axioms sqrt_two_bounds
#print axioms lower_constant_bounds
#print axioms catalogue_gap_bounds
#print axioms main_subcase

end FreezeTag
