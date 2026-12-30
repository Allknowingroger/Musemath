import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Non-progress subcases for `e-frac-matching-local`, under own
explicit definitions.  The posed question -- whether a maximal
fractional matching can be computed in `o(Δ) + O(log* n)` rounds
in the LOCAL model (catalogue known: an `O(Δ)` upper bound, an
`Ω(log Δ / log log Δ)` lower bound) -- is untouched.  What is
proved here is only the elementary calculus around it: loads are
nonnegative and at most one, the value is at most `n / 2`, the
saturated vertices of a maximal fractional matching form a vertex
cover and the unsaturated vertices an independent set, a maximal
fractional matching has at least half the value of any fractional
matching (the two-approximation shadow), the uniform `1/Δ`
weighting is a fractional matching, scaling down preserves the
property, integral-valued fractional matchings select at most one
edge at each vertex, and the scale arithmetic behind the round
bounds.
-/

namespace FracMatchingSubcases

open Finset

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- The load of a vertex: total incident weight. -/
def load (x : Fin n → Fin n → ℝ) (v : Fin n) : ℝ := ∑ u, x v u

/-- A fractional matching: nonnegative symmetric weights supported
on edges, load at most one at every vertex. -/
def IsFracMatching (adj : Fin n → Fin n → Prop)
    (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, 0 ≤ x u v) ∧ (∀ u v, ¬ adj u v → x u v = 0) ∧
    (∀ u v, x u v = x v u) ∧ (∀ v, load x v ≤ 1)

/-- The value: half the total load, each edge counted twice. -/
noncomputable def value (x : Fin n → Fin n → ℝ) : ℝ := (∑ v, load x v) / 2

/-- Maximal: every edge has a saturated endpoint. -/
def IsMaximal (adj : Fin n → Fin n → Prop)
    (x : Fin n → Fin n → ℝ) : Prop :=
  IsFracMatching adj x ∧
    ∀ u v, adj u v → load x u = 1 ∨ load x v = 1

theorem load_nonneg {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) (v : Fin n) : 0 ≤ load x v :=
  Finset.sum_nonneg fun u _ => hx.1 v u

theorem load_le_one {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) (v : Fin n) : load x v ≤ 1 :=
  hx.2.2.2 v

theorem sum_load_le {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) : ∑ v, load x v ≤ n := by
  calc ∑ v, load x v ≤ ∑ _v : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => hx.2.2.2 v
    _ = n := by simp

theorem value_le {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) : value x ≤ n / 2 := by
  unfold value
  linarith [sum_load_le hx]

theorem value_nonneg {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) : 0 ≤ value x := by
  unfold value
  have h : 0 ≤ ∑ v, load x v :=
    Finset.sum_nonneg fun v _ => load_nonneg hx v
  linarith

/-- The saturated vertices of a maximal fractional matching form
a vertex cover. -/
theorem saturated_vertex_cover {x : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) {u v : Fin n} (h : adj u v) :
    load x u = 1 ∨ load x v = 1 :=
  hx.2 u v h

/-- The unsaturated vertices form an independent set. -/
theorem unsaturated_independent {x : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) {u v : Fin n}
    (hu : load x u < 1) (hv : load x v < 1) : ¬ adj u v := by
  intro h
  rcases hx.2 u v h with h1 | h1 <;> linarith

/-- Every neighbour of an unsaturated vertex is saturated. -/
theorem neighbour_saturated {x : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) {u v : Fin n}
    (hu : load x u < 1) (h : adj u v) : load x v = 1 := by
  rcases hx.2 u v h with h1 | h1
  · linarith
  · exact h1

/-- The value is at least half the number of saturated vertices. -/
theorem card_saturated_le {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x) :
    ((Finset.univ.filter fun v => load x v = 1).card : ℝ) / 2
      ≤ value x := by
  unfold value
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => load x v = 1),
        load x v
      ≤ ∑ v, load x v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => load_nonneg hx v)
  have h2 : ∑ v ∈ Finset.univ.filter (fun v => load x v = 1),
        load x v
      = ((Finset.univ.filter fun v => load x v = 1).card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp
  linarith

/-- Per-vertex shadow of the two-approximation argument. -/
theorem load_le_of_maximal {x y : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) (hy : IsFracMatching adj y) (v : Fin n) :
    load y v ≤ load x v + ∑ u, y v u * load x u := by
  have hterm : 0 ≤ ∑ u, y v u * load x u :=
    Finset.sum_nonneg fun u _ =>
      mul_nonneg (hy.1 v u) (load_nonneg hx.1 u)
  by_cases hv : load x v = 1
  · have := hy.2.2.2 v
    linarith
  · have hlt : load x v < 1 := lt_of_le_of_ne (hx.1.2.2.2 v) hv
    have hEq : load y v = ∑ u, y v u * load x u := by
      show (∑ u, y v u) = ∑ u, y v u * load x u
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : adj v u
      · rw [neighbour_saturated hx hlt h, mul_one]
      · rw [hy.2.1 v u h, zero_mul]
    linarith [load_nonneg hx.1 v]

/-- A maximal fractional matching has at least half the value of
any fractional matching. -/
theorem value_le_two_mul_of_maximal {x y : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) (hy : IsFracMatching adj y) :
    value y ≤ 2 * value x := by
  have hsum : ∑ v, load y v
      ≤ ∑ v, (load x v + ∑ u, y v u * load x u) :=
    Finset.sum_le_sum fun v _ => load_le_of_maximal hx hy v
  rw [Finset.sum_add_distrib] at hsum
  have hswap : ∑ v, ∑ u, y v u * load x u
      = ∑ u, load x u * load y u := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    unfold load
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [hy.2.2.1 v u]
    ring
  rw [hswap] at hsum
  have hle : ∑ u, load x u * load y u ≤ ∑ u, load x u := by
    apply Finset.sum_le_sum
    intro u _
    have h1 := load_nonneg hx.1 u
    have h2 := hy.2.2.2 u
    nlinarith
  unfold value
  linarith

/-- The uniform `1/Δ` weighting is a fractional matching when
every vertex has at most `Δ` neighbours. -/
theorem uniform_isFracMatching [DecidableRel adj] {Δ : ℕ} (hΔ : 0 < Δ)
    (hsymm : ∀ u v, adj u v → adj v u)
    (hdeg : ∀ v, (Finset.univ.filter fun u => adj v u).card ≤ Δ) :
    IsFracMatching adj
      (fun u v => if adj u v then (Δ : ℝ)⁻¹ else 0) := by
  refine ⟨fun u v => by positivity, fun u v h => by simp [h],
    fun u v => ?_, fun v => ?_⟩
  · by_cases h : adj u v
    · simp [h, hsymm u v h]
    · by_cases h' : adj v u
      · exact absurd (hsymm v u h') h
      · simp [h, h']
  · unfold load
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have hcard : ((Finset.univ.filter fun u => adj v u).card : ℝ)
        ≤ Δ := by exact_mod_cast hdeg v
    calc ((Finset.univ.filter fun u => adj v u).card : ℝ) * (Δ : ℝ)⁻¹
        ≤ (Δ : ℝ) * (Δ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hΔ')

theorem zero_isFracMatching :
    IsFracMatching adj (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun v => ?_⟩
  unfold load
  simp

/-- The zero matching is maximal exactly when there are no
edges. -/
theorem zero_maximal_iff :
    IsMaximal adj (fun _ _ => 0) ↔ ∀ u v, ¬ adj u v := by
  constructor
  · intro h u v huv
    rcases h.2 u v huv with h1 | h1 <;>
      simp [load] at h1
  · intro h
    exact ⟨zero_isFracMatching, fun u v huv => absurd huv (h u v)⟩

/-- Scaling down by a factor in `[0, 1]` preserves fractional
matchings. -/
theorem smul_isFracMatching {x : Fin n → Fin n → ℝ} {c : ℝ}
    (hx : IsFracMatching adj x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsFracMatching adj (fun u v => c * x u v) := by
  refine ⟨fun u v => mul_nonneg hc0 (hx.1 u v),
    fun u v h => by show c * x u v = 0; rw [hx.2.1 u v h, mul_zero],
    fun u v => by show c * x u v = c * x v u; rw [hx.2.2.1 u v], fun v => ?_⟩
  have h1 := load_nonneg hx v
  have h2 := hx.2.2.2 v
  unfold load at h1 h2 ⊢
  rw [← Finset.mul_sum]
  nlinarith

/-- An integral-valued fractional matching selects at most one
edge at each vertex. -/
theorem integral_at_most_one {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching adj x)
    {v u w : Fin n} (huw : u ≠ w)
    (hu : x v u = 1) (hw : x v w = 1) : False := by
  have hle : x v u + x v w ≤ load x v := by
    unfold load
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({u, w} : Finset (Fin n))) (t := Finset.univ)
      (Finset.subset_univ _)
      (fun i _ _ => hx.1 v i)
    rwa [Finset.sum_pair huw] at h
  have := hx.2.2.2 v
  linarith

/-- Scale arithmetic: `log*`-style iterated bounds sit far below
`Δ` itself; here simply `k < 2^k`, so a `log Δ / log log Δ`
lower bound is sublinear in `Δ`. -/
theorem scale_window (k : ℕ) : k < 2 ^ k :=
  Nat.lt_two_pow_self

theorem main_subcase {x y : Fin n → Fin n → ℝ}
    (hx : IsMaximal adj x) (hy : IsFracMatching adj y) :
    value y ≤ 2 * value x ∧ value x ≤ n / 2 ∧
      ((Finset.univ.filter fun v => load x v = 1).card : ℝ) / 2
        ≤ value x :=
  ⟨value_le_two_mul_of_maximal hx hy, value_le hx.1,
    card_saturated_le hx.1⟩

#print axioms load_nonneg
#print axioms load_le_one
#print axioms sum_load_le
#print axioms value_le
#print axioms value_nonneg
#print axioms saturated_vertex_cover
#print axioms unsaturated_independent
#print axioms neighbour_saturated
#print axioms card_saturated_le
#print axioms load_le_of_maximal
#print axioms value_le_two_mul_of_maximal
#print axioms uniform_isFracMatching
#print axioms zero_isFracMatching
#print axioms zero_maximal_iff
#print axioms smul_isFracMatching
#print axioms integral_at_most_one
#print axioms scale_window
#print axioms main_subcase

end FracMatchingSubcases
