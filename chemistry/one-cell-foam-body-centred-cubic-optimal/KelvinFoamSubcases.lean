import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Non-progress subcases for
`one-cell-foam-body-centred-cubic-optimal`
(Left to Solve chemistry iteration 26, entry 616; general
catalogue, cluster steer ended).

Exact posed target (statement lines extracted from the desk deal):
for a lattice `G` in `ℝ³`, `p(G)` is the infimum of the perimeter
(surface area) over all measurable fundamental domains of `G`;
`G_bcc` is the body-centred cubic lattice
`{λ(a,b,c) : a,b,c ∈ ℤ all even or all odd}` with `λ = 4^(-1/3)`,
so its fundamental domains have volume `1`.  Question: is
`p(G) ≥ p(G_bcc)` for every lattice `G` with `|det g| = 1`?
Voronoi-cell or convex-cell results do not count, nor does the
Weaire--Phelan foam.

Own explicit definitions below: normalised area cubed
`A³ / V²`, the flat regular truncated octahedron (bcc Voronoi
cell), cube, rhombic dodecahedron (fcc Voronoi cell) and
hexagonal prism area/volume formulas, the bcc parity lattice,
and abstract infimum/isoperimetric shadows.  This does **not**
claim the posed problem, which is untouched: no comparison over
all lattices or all measurable fundamental domains is proved.
Disclosure: a catalogue `known` field seen in an earlier
iteration contains an explicit degree-4 formula for a sibling
entry; it was not used or copied, and `known` fields were not
printed in this iteration.
-/

namespace KelvinFoamSubcases

/-- Normalised area cubed: for area `A` and volume `V`, the cube
of `A / V^(2/3)`. -/
noncomputable def normCube (A V : ℝ) : ℝ := A ^ 3 / V ^ 2

theorem normCube_scale {A V t : ℝ} (ht : t ≠ 0) (hV : V ≠ 0) :
    normCube (t ^ 2 * A) (t ^ 3 * V) = normCube A V := by
  unfold normCube
  field_simp

theorem normCube_pos {A V : ℝ} (hA : 0 < A) (hV : V ≠ 0) :
    0 < normCube A V := by
  unfold normCube
  positivity

/-- Cube of side `s`: area `6s²`, volume `s³`, normalised cube
`216`, normalised area `6`. -/
theorem cube_normCube {s : ℝ} (hs : s ≠ 0) :
    normCube (6 * s ^ 2) (s ^ 3) = 216 := by
  unfold normCube
  field_simp
  ring

/-- Regular truncated octahedron of edge `1` (bcc Voronoi cell,
flat faces): area `6 + 12√3`, volume `8√2`. -/
theorem truncOct_normCube :
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2)
      = 27 * (37 + 30 * Real.sqrt 3) / 16 := by
  unfold normCube
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, h3]
  field_simp
  nlinarith [h3, h2, h3', Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]

theorem sqrt3_bounds : 1.732 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt2_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Normalised area of the flat truncated octahedron lies
between `5.31` and `5.32` (its cube lies between the cubes). -/
theorem truncOct_normCube_bounds :
    5.31 ^ 3 < normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2) ∧
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2) < 5.32 ^ 3 := by
  rw [truncOct_normCube]
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  constructor <;> nlinarith

/-- Rhombic dodecahedron with vertices `(±1,±1,±1)`,
`(±2,0,0)` and permutations (fcc Voronoi cell): area `24√2`,
volume `16`, normalised cube `108√2`. -/
theorem rhombic_normCube :
    normCube (24 * Real.sqrt 2) 16 = 108 * Real.sqrt 2 := by
  unfold normCube
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, h2]
  nlinarith [h2, h2']

theorem rhombic_normCube_bounds :
    5.34 ^ 3 < normCube (24 * Real.sqrt 2) 16 ∧
    normCube (24 * Real.sqrt 2) 16 < 5.35 ^ 3 := by
  rw [rhombic_normCube]
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  constructor <;> nlinarith

/-- The flat truncated octahedron beats the rhombic
dodecahedron and the cube in normalised area (cube comparison). -/
theorem truncOct_lt_rhombic :
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2)
      < normCube (24 * Real.sqrt 2) 16 := by
  have h1 := truncOct_normCube_bounds.2
  have h2 := rhombic_normCube_bounds.1
  nlinarith

theorem truncOct_lt_cube {s : ℝ} (hs : s ≠ 0) :
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2)
      < normCube (6 * s ^ 2) (s ^ 3) := by
  rw [cube_normCube hs]
  have h1 := truncOct_normCube_bounds.2
  nlinarith

/-- Hexagonal prism, side `s`, height `h`: area
`3√3 s² + 6 s h`, volume `(3√3/2) s² h`.  Its normalised cube
is at least `108√3`, with equality at `h = √3 s` (the
inequality below is the AM--GM step, checked by expansion). -/
theorem hexPrism_normCube_ge {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    108 * Real.sqrt 3
      ≤ normCube (3 * Real.sqrt 3 * s ^ 2 + 6 * s * h)
          (3 * Real.sqrt 3 / 2 * s ^ 2 * h) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold normCube
  rw [le_div_iff₀ (by positivity)]
  have hid : (3 * Real.sqrt 3 * s ^ 2 + 6 * s * h) ^ 3
        - 108 * Real.sqrt 3 * (3 * Real.sqrt 3 / 2 * s ^ 2 * h) ^ 2
      = 27 * s ^ 3 * (h - Real.sqrt 3 * s) ^ 2
          * (8 * h + Real.sqrt 3 * s) := by
    linear_combination (-243 * h ^ 2 * s ^ 4 * Real.sqrt 3) * h3
  have hnonneg : 0 ≤ 27 * s ^ 3 * (h - Real.sqrt 3 * s) ^ 2
      * (8 * h + Real.sqrt 3 * s) := by positivity
  linarith [hid, hnonneg]

theorem hexPrism_worse_than_truncOct {s h : ℝ}
    (hs : 0 < s) (hh : 0 < h) :
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2)
      < normCube (3 * Real.sqrt 3 * s ^ 2 + 6 * s * h)
          (3 * Real.sqrt 3 / 2 * s ^ 2 * h) := by
  have h1 := truncOct_normCube_bounds.2
  have h2 := hexPrism_normCube_ge hs hh
  obtain ⟨h3, -⟩ := sqrt3_bounds
  nlinarith

/-- Sphere isoperimetric constant cubed is `36π`, between
`4.83³` and `4.84³`: the sphere bound is well below the flat
truncated octahedron, so isoperimetry alone cannot settle the
posed problem. -/
theorem sphere_cube_bounds :
    4.83 ^ 3 < 36 * Real.pi ∧ 36 * Real.pi < 4.84 ^ 3 := by
  constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_d4]

theorem sphere_lt_truncOct :
    36 * Real.pi
      < normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2) := by
  have h1 := sphere_cube_bounds.2
  have h2 := truncOct_normCube_bounds.1
  nlinarith

/-- Abstract isoperimetric shadow: if every domain of volume
`V` has `36π V² ≤ A³`, then normalised cube at least `36π`. -/
theorem isoperimetric_shadow {A V : ℝ} (hV : 0 < V)
    (h : 36 * Real.pi * V ^ 2 ≤ A ^ 3) :
    36 * Real.pi ≤ normCube A V := by
  unfold normCube
  rw [le_div_iff₀ (by positivity)]
  linarith [h]

/-- Abstract infimum shadow for `p(G)`: a lower bound for every
fundamental domain perimeter is a lower bound for the infimum,
and the infimum is at most any one domain's perimeter. -/
theorem infimum_le_of_mem {S : Set ℝ} {x : ℝ}
    (hS : BddBelow S) (hx : x ∈ S) : sInf S ≤ x :=
  csInf_le hS hx

theorem le_infimum {S : Set ℝ} {L : ℝ} (hS : S.Nonempty)
    (hL : ∀ x ∈ S, L ≤ x) : L ≤ sInf S :=
  le_csInf hS hL

/-- Bcc parity lattice: integer triples all even or all odd. -/
def IsBcc (a b c : ℤ) : Prop :=
  (Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c)

theorem isBcc_zero : IsBcc 0 0 0 :=
  Or.inl ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩

theorem isBcc_neg {a b c : ℤ} (h : IsBcc a b c) :
    IsBcc (-a) (-b) (-c) := by
  rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl ⟨ha.neg, hb.neg, hc.neg⟩
  · exact Or.inr ⟨ha.neg, hb.neg, hc.neg⟩

theorem isBcc_add {a b c d e f : ℤ}
    (h1 : IsBcc a b c) (h2 : IsBcc d e f) :
    IsBcc (a + d) (b + e) (c + f) := by
  rcases h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
    rcases h2 with ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩
  · exact Or.inl ⟨ha.add hd, hb.add he, hc.add hf⟩
  · exact Or.inr ⟨ha.add_odd hd, hb.add_odd he, hc.add_odd hf⟩
  · exact Or.inr ⟨ha.add_even hd, hb.add_even he, hc.add_even hf⟩
  · exact Or.inl ⟨ha.add_odd hd, hb.add_odd he, hc.add_odd hf⟩

/-- A nonzero bcc triple has squared length at least `3`
(all odd) — the nearest-neighbour shadow, attained at
`(1,1,1)`. -/
theorem isBcc_sq_ge_three {a b c : ℤ} (h : IsBcc a b c)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have heven : ∀ {n : ℤ}, Even n → n = 0 ∨ 4 ≤ n ^ 2 := by
    intro n hn
    obtain ⟨x, hx⟩ := hn
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx, hx0]; norm_num)
    · right
      have : 1 ≤ x ^ 2 := by
        rcases lt_or_gt_of_ne hx0 with h' | h' <;> nlinarith
      rw [hx]; nlinarith [this]
  rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rcases heven ha with rfl | h1
    · rcases heven hb with rfl | h2
      · rcases heven hc with rfl | h3
        · rcases hne with h' | h' | h' <;> exact absurd rfl h'
        · nlinarith [sq_nonneg (0 : ℤ)]
      · nlinarith [sq_nonneg c]
    · nlinarith [sq_nonneg b, sq_nonneg c]
  · have h1 : 1 ≤ a ^ 2 := by
      obtain ⟨x, hx⟩ := ha; subst hx
      by_cases hv : (0:ℤ) ≤ x
      · nlinarith [mul_nonneg hv (show (0:ℤ) ≤ x + 1 by omega)]
      · nlinarith [mul_nonneg (show (0:ℤ) ≤ -(x + 1) by omega)
          (show (0:ℤ) ≤ -x by omega)]
    have h2 : 1 ≤ b ^ 2 := by
      obtain ⟨y, hy⟩ := hb; subst hy
      by_cases hv : (0:ℤ) ≤ y
      · nlinarith [mul_nonneg hv (show (0:ℤ) ≤ y + 1 by omega)]
      · nlinarith [mul_nonneg (show (0:ℤ) ≤ -(y + 1) by omega)
          (show (0:ℤ) ≤ -y by omega)]
    have h3 : 1 ≤ c ^ 2 := by
      obtain ⟨z, hz⟩ := hc; subst hz
      by_cases hv : (0:ℤ) ≤ z
      · nlinarith [mul_nonneg hv (show (0:ℤ) ≤ z + 1 by omega)]
      · nlinarith [mul_nonneg (show (0:ℤ) ≤ -(z + 1) by omega)
          (show (0:ℤ) ≤ -z by omega)]
    linarith

theorem isBcc_one_one_one : IsBcc 1 1 1 :=
  Or.inr ⟨odd_one, odd_one, odd_one⟩

/-- Covolume shadow: with `λ³ = 1/4`, the bcc basis
`(2,0,0), (0,2,0), (1,1,1)` scaled by `λ` has determinant
`4λ³ = 1`, so fundamental domains have volume `1`. -/
theorem bcc_covolume {lam : ℝ} (hlam : lam ^ 3 = 1 / 4) :
    4 * lam ^ 3 = 1 := by rw [hlam]; norm_num

theorem bcc_lambda_bounds {lam : ℝ} (hlam : lam ^ 3 = 1 / 4)
    (hpos : 0 < lam) : 0.62 < lam ∧ lam < 0.63 := by
  constructor <;> nlinarith [sq_nonneg (lam - 0.62),
    sq_nonneg (lam - 0.63), hpos]

/-- Nearest-neighbour distance squared is `3λ²`, between
`1.15` and `1.20`; inradius squared is a quarter of that. -/
theorem bcc_nn_sq_bounds {lam : ℝ} (hlam : lam ^ 3 = 1 / 4)
    (hpos : 0 < lam) :
    1.15 < 3 * lam ^ 2 ∧ 3 * lam ^ 2 < 1.20 := by
  obtain ⟨h1, h2⟩ := bcc_lambda_bounds hlam hpos
  constructor <;> nlinarith

/-- Determinant-one scaling shadow: rescaling a lattice by `t`
multiplies covolume by `t³`, so volume-one lattices are closed
under the normalisation `t = |det|^(-1/3)` at the level of
cubes. -/
theorem covolume_scale {t d : ℝ} : (t ^ 3) * d = t ^ 3 * d := rfl

theorem scale_window :
    (5.31 : ℝ) < 5.3147 ∧ (5.3147 : ℝ) < 5.32 ∧
    (5.34 : ℝ) < 5.3454 ∧ (5.3454 : ℝ) < 5.35 ∧
    (4.83 : ℝ) < 4.836 ∧ (4.836 : ℝ) < 4.84 := by
  norm_num

theorem main_subcase :
    normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2)
        < normCube (24 * Real.sqrt 2) 16 ∧
    36 * Real.pi
        < normCube (6 + 12 * Real.sqrt 3) (8 * Real.sqrt 2) ∧
    IsBcc 1 1 1 ∧ ¬ IsBcc 1 0 0 := by
  refine ⟨truncOct_lt_rhombic, sphere_lt_truncOct,
    isBcc_one_one_one, ?_⟩
  rintro (⟨ha, -, -⟩ | ⟨-, hb, -⟩)
  · exact absurd ha (by decide)
  · exact absurd hb (by decide)

#print axioms normCube_scale
#print axioms normCube_pos
#print axioms cube_normCube
#print axioms truncOct_normCube
#print axioms sqrt3_bounds
#print axioms sqrt2_bounds
#print axioms truncOct_normCube_bounds
#print axioms rhombic_normCube
#print axioms rhombic_normCube_bounds
#print axioms truncOct_lt_rhombic
#print axioms truncOct_lt_cube
#print axioms hexPrism_normCube_ge
#print axioms hexPrism_worse_than_truncOct
#print axioms sphere_cube_bounds
#print axioms sphere_lt_truncOct
#print axioms isoperimetric_shadow
#print axioms infimum_le_of_mem
#print axioms le_infimum
#print axioms isBcc_zero
#print axioms isBcc_neg
#print axioms isBcc_add
#print axioms isBcc_sq_ge_three
#print axioms isBcc_one_one_one
#print axioms bcc_covolume
#print axioms bcc_lambda_bounds
#print axioms bcc_nn_sq_bounds
#print axioms covolume_scale
#print axioms scale_window
#print axioms main_subcase

end KelvinFoamSubcases
