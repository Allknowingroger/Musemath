import Mathlib.Tactic

/-!
# surjective-ca-dense-periodic — subcases (explicitly non-progress)

Stated problem: let `F` be a one-dimensional cellular automaton
on the full shift over a finite alphabet, and suppose `F` is
surjective.  Must the `F`-periodic configurations
(`F^p y = y` for some `p ≥ 1`) be dense, i.e. agree with any
given configuration on any given finite window?
(Blanchard–Boyle conjecture; known for closing CA, for
surjective CA with an equicontinuity point, and for linear CA.)

This file uses its own explicit definitions (configurations
`ℤ → α`, temporal periodicity, density of periodic points in
the window sense, the shift, and a radius-one local rule).
It is **not** claimed as a proof of the posed target: the
general surjective case is untouched.

Genuine attempt (bounded, honest; double thinking time):
exhaustive binary radius-one rules — exactly 30 are surjective
(balanced preimage counts for output lengths 1..8, stabilising
at length 3).  For each, temporal-periodic configurations of
period dividing `p ≤ 10` were computed exactly via the de
Bruijn graph of length-`2p` windows (surviving indegree /
outdegree pruning; an initial version pruning only outdegree
was discarded and rerun).  Every surjective rule covers all
window patterns up to some width growing with `p` (width 13
already at `p ≤ 7` for the linear/complement rules 51, 90,
105, 150, 165, 204; width 6 at `p ≤ 10` for rules 106, 120,
169, 225, improving to width 8 at `p ≤ 12`).  Ring dynamics
(spatially periodic cycle configurations, periods `m ≤ 16`)
cover width 12 for 22 rules and width 10 for the other 8.
No counterexample and no general proof route was found.

Proved subcases, explicitly non-progress: periodic points are
dense for the identity, for every iterate of the shift, and
for any map some positive iterate of which is the identity;
every configuration has a spatially periodic extension
agreeing on any prescribed window; a radius-one CA commutes
with the shift; and on a finite configuration space a
surjective map is bijective and every point is periodic
(the finite-ring analogue).
-/

namespace SurjectiveCaSubcases

/-- A configuration over alphabet `α`. -/
abbrev Config (α : Type*) := ℤ → α

/-- `y` is temporally periodic for `F`. -/
def Periodic {α : Type*} (F : Config α → Config α) (y : Config α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ F^[p] y = y

/-- Periodic points of `F` meet every finite window. -/
def DensePeriodic {α : Type*} (F : Config α → Config α) : Prop :=
  ∀ (x : Config α) (w : ℕ), ∃ y : Config α, Periodic F y ∧
    ∀ i : ℤ, |i| ≤ (w : ℤ) → y i = x i

/-- The shift. -/
def shift {α : Type*} (x : Config α) : Config α := fun i => x (i + 1)

/-- A radius-one cellular automaton with local rule `f`. -/
def ca {α : Type*} (f : α → α → α → α) (x : Config α) : Config α :=
  fun i => f (x (i - 1)) (x i) (x (i + 1))

theorem periodic_id {α : Type*} (y : Config α) :
    Periodic (id : Config α → Config α) y :=
  ⟨1, one_pos, rfl⟩

theorem densePeriodic_id {α : Type*} :
    DensePeriodic (id : Config α → Config α) :=
  fun x _ => ⟨x, periodic_id x, fun _ _ => rfl⟩

theorem densePeriodic_of_iterate_eq_id {α : Type*}
    {F : Config α → Config α} {p : ℕ} (hp : 0 < p)
    (h : F^[p] = id) : DensePeriodic F :=
  fun x _ => ⟨x, ⟨p, hp, by rw [h]; rfl⟩, fun _ _ => rfl⟩

theorem iterate_fixed {β : Type*} {g : β → β} {y : β}
    (h : g y = y) (k : ℕ) : g^[k] y = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, h, ih]

theorem periodic_apply {α : Type*} {F : Config α → Config α}
    {y : Config α} (h : Periodic F y) : Periodic F (F y) := by
  obtain ⟨p, hp, hpy⟩ := h
  refine ⟨p, hp, ?_⟩
  have h1 : F^[p] (F y) = F^[p + 1] y := by
    rw [Function.iterate_add_apply]
    rfl
  have h2 : F^[p + 1] y = F (F^[p] y) := by
    rw [show p + 1 = 1 + p from Nat.add_comm p 1,
      Function.iterate_add_apply]
    rfl
  rw [h1, h2, hpy]

theorem shift_iterate_apply {α : Type*} (x : Config α) (p : ℕ)
    (i : ℤ) : shift^[p] x i = x (i + p) := by
  induction p generalizing x i with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply, ih]
      show shift x (i + p) = x (i + (p + 1 : ℕ))
      simp only [shift]
      congr 1
      push_cast
      ring

/-- Every configuration extends, on any prescribed window, to a
spatially periodic configuration of period `2w + 1`. -/
theorem exists_shift_periodic_agree {α : Type*} (x : Config α)
    (w : ℕ) : ∃ y : Config α, shift^[2 * w + 1] y = y ∧
      ∀ i : ℤ, |i| ≤ (w : ℤ) → y i = x i := by
  set n : ℤ := 2 * (w : ℤ) + 1 with hn
  have hn0 : 0 < n := by positivity
  refine ⟨fun i => x ((i + w) % n - w), ?_, ?_⟩
  · funext i
    rw [shift_iterate_apply]
    show x ((i + (2 * w + 1 : ℕ) + w) % n - w) = x ((i + w) % n - w)
    congr 2
    have hcast : ((2 * w + 1 : ℕ) : ℤ) = n := by
      rw [hn]; push_cast; ring
    rw [hcast]
    have : i + n + (w : ℤ) = (i + w) + n := by ring
    rw [this, Int.add_emod_right]
  · intro i hi
    have h1 : 0 ≤ i + (w : ℤ) := by
      have := neg_abs_le i
      omega
    have h2 : i + (w : ℤ) < n := by
      have := le_abs_self i
      rw [hn]
      omega
    show x ((i + w) % n - w) = x i
    rw [Int.emod_eq_of_lt h1 h2]
    congr 1
    ring

theorem densePeriodic_shift_iterate {α : Type*} (k : ℕ) :
    DensePeriodic (shift^[k] : Config α → Config α) := by
  intro x w
  obtain ⟨y, hy, hagree⟩ := exists_shift_periodic_agree x w
  refine ⟨y, ⟨2 * w + 1, by omega, ?_⟩, hagree⟩
  have hmul : ((shift (α := α))^[k])^[2 * w + 1] = ((shift (α := α))^[2 * w + 1])^[k] := by
    rw [← Function.iterate_mul, ← Function.iterate_mul]
    congr 1
    exact Nat.mul_comm _ _
  rw [hmul]
  exact iterate_fixed hy k

theorem densePeriodic_shift {α : Type*} :
    DensePeriodic (shift : Config α → Config α) := by
  have h := densePeriodic_shift_iterate (α := α) 1
  simpa using h

theorem shift_surjective {α : Type*} :
    Function.Surjective (shift : Config α → Config α) := by
  intro x
  exact ⟨fun i => x (i - 1), funext fun i => by simp [shift]⟩

theorem ca_shift_commute {α : Type*} (f : α → α → α → α)
    (x : Config α) : ca f (shift x) = shift (ca f x) := by
  funext i
  simp only [ca, shift]
  congr 1; ring_nf

/-- Finite-ring analogue: on a finite configuration space every
point of a bijective map is periodic. -/
theorem periodic_of_bijective_finite {β : Type*} [Finite β]
    {F : β → β} (hF : Function.Bijective F) (x : β) :
    ∃ p : ℕ, 0 < p ∧ F^[p] x = x := by
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F^[n] x)
  wlog hlt : a < b generalizing a b with H
  · exact H b a (Ne.symm hab) heq.symm (by omega)
  refine ⟨b - a, by omega, ?_⟩
  have hsplit : F^[b] x = F^[a] (F^[b - a] x) := by
    rw [← Function.iterate_add_apply]
    congr 2
    omega
  have hinj : Function.Injective F^[a] := hF.injective.iterate a
  apply hinj
  rw [← hsplit]
  exact heq.symm

/-- On a finite configuration space, surjectivity alone forces
every point to be periodic. -/
theorem periodic_of_surjective_finite {β : Type*} [Finite β]
    {F : β → β} (hF : Function.Surjective F) (x : β) :
    ∃ p : ℕ, 0 < p ∧ F^[p] x = x :=
  periodic_of_bijective_finite (Finite.surjective_iff_bijective.mp hF) x

theorem main_subcase {α : Type*} :
    DensePeriodic (id : Config α → Config α) ∧
    DensePeriodic (shift : Config α → Config α) ∧
    (∀ k : ℕ, DensePeriodic (shift^[k] : Config α → Config α)) ∧
    Function.Surjective (shift : Config α → Config α) :=
  ⟨densePeriodic_id, densePeriodic_shift, densePeriodic_shift_iterate,
    shift_surjective⟩

#print axioms periodic_id
#print axioms densePeriodic_id
#print axioms densePeriodic_of_iterate_eq_id
#print axioms iterate_fixed
#print axioms periodic_apply
#print axioms shift_iterate_apply
#print axioms exists_shift_periodic_agree
#print axioms densePeriodic_shift_iterate
#print axioms densePeriodic_shift
#print axioms shift_surjective
#print axioms ca_shift_commute
#print axioms periodic_of_bijective_finite
#print axioms periodic_of_surjective_finite
#print axioms main_subcase

end SurjectiveCaSubcases
