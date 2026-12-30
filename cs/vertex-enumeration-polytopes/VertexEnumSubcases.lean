import Mathlib.Tactic

/-!
Non-progress subcases for `vertex-enumeration-polytopes`, under
own explicit definitions.  The posed question -- whether the
vertices of a bounded polyhedron given by inequalities can be
enumerated in output-polynomial time (catalogue known: open for
polytopes; NP-hard for unbounded polyhedra, Khachiyan et al.
2008) -- is untouched.  What is proved here is only the
elementary calculus around it: the feasible set of a system of
linear inequalities is convex, adding a constraint only shrinks
it, a redundant constraint does not change it, vertices as
extreme points (no nontrivial midpoint representation), the
`2 ^ d` binary vertices of the `d`-cube described by `2 * d`
constraints (so the output itself can be exponential in the
dimension), the origin and unit points as vertices of the
simplex, the number of candidate bases `Nat.choose m d` and its
crude bounds, feasible bases at least as many as the vertices
they surject onto (degeneracy shadow), an enumeration listing
each vertex at least once is at least as long as the vertex
count, and scale arithmetic.
-/

namespace VertexEnumSubcases

open Finset

/-- Feasible set of `a i ⬝ x ≤ b i` for all constraints `i`. -/
def feas {d m : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ) :
    Set (Fin d → ℝ) :=
  {x | ∀ i, ∑ j, a i j * x j ≤ b i}

/-- A vertex (extreme point): in the set, and not the midpoint
of two points of the set unless they coincide with it. -/
def IsVertex {d : ℕ} (P : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  x ∈ P ∧ ∀ y z : Fin d → ℝ, y ∈ P → z ∈ P →
    x = (2 : ℝ)⁻¹ • (y + z) → y = x ∧ z = x

/-- The unit cube. -/
def cube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1}

/-- The standard simplex. -/
def simplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

/-- Feasible sets are convex: convex combinations stay feasible. -/
theorem feas_convex {d m : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ feas a b) (hy : y ∈ feas a b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • x + t • y ∈ feas a b := by
  intro i
  have hsum : ∑ j, a i j * (s • x + t • y) j
      = s * (∑ j, a i j * x j) + t * (∑ j, a i j * y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  calc s * (∑ j, a i j * x j) + t * (∑ j, a i j * y j)
      ≤ s * b i + t * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hs)
          (mul_le_mul_of_nonneg_left (hy i) ht)
    _ = b i := by rw [← add_mul, hst, one_mul]

/-- Midpoint of two feasible points is feasible. -/
theorem feas_midpoint {d m : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ feas a b) (hy : y ∈ feas a b) :
    (2 : ℝ)⁻¹ • (x + y) ∈ feas a b := by
  have h := feas_convex a b hx hy (s := (2 : ℝ)⁻¹) (t := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [smul_add]
  rwa [heq] at h

/-- Adding one more constraint only shrinks the feasible set. -/
theorem feas_add_constraint_le {d m : ℕ} (a : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (c : Fin d → ℝ) (e : ℝ) :
    {x ∈ feas a b | ∑ j, c j * x j ≤ e} ⊆ feas a b :=
  fun _ hx => hx.1

/-- A redundant constraint does not change the feasible set. -/
theorem feas_redundant {d m : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (c : Fin d → ℝ) (e : ℝ)
    (hred : ∀ x ∈ feas a b, ∑ j, c j * x j ≤ e) :
    {x ∈ feas a b | ∑ j, c j * x j ≤ e} = feas a b := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, hred x hx⟩⟩

/-- Scaling all right-hand sides by a nonnegative factor scales
feasible points the same way. -/
theorem feas_smul {d m : ℕ} (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ feas a b) {s : ℝ} (hs : 0 ≤ s) :
    s • x ∈ feas a (fun i => s * b i) := by
  intro i
  have hsum : ∑ j, a i j * (s • x) j = s * ∑ j, a i j * x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (hx i) hs

/-- A vertex has no nontrivial midpoint representation. -/
theorem vertex_midpoint_eq {d : ℕ} {P : Set (Fin d → ℝ)} {x y z : Fin d → ℝ}
    (hx : IsVertex P x) (hy : y ∈ P) (hz : z ∈ P)
    (hmid : x = (2 : ℝ)⁻¹ • (y + z)) : y = z := by
  obtain ⟨h1, h2⟩ := hx.2 y z hy hz hmid
  rw [h1, h2]

/-- Binary points of the cube are vertices. -/
theorem binary_isVertex_cube {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) : IsVertex (cube d) x := by
  constructor
  · intro j
    rcases hx j with h | h <;> rw [h] <;> norm_num
  · intro y z hy hz hmid
    have hcoord : ∀ j, y j = x j ∧ z j = x j := by
      intro j
      have hmidj : x j = (2 : ℝ)⁻¹ * (y j + z j) := by
        have := congrFun hmid j
        simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using this
      obtain ⟨hy0, hy1⟩ := hy j
      obtain ⟨hz0, hz1⟩ := hz j
      rcases hx j with h | h <;> rw [h] at hmidj ⊢ <;> constructor <;> linarith
    exact ⟨funext fun j => (hcoord j).1, funext fun j => (hcoord j).2⟩

/-- The binary points of the `d`-cube number exactly `2 ^ d`,
although the cube is described by `2 * d` constraints: the
output of vertex enumeration can be exponential in `d`. -/
theorem card_binary_cube (d : ℕ) :
    ((Finset.univ : Finset (Fin d → Bool)).image
      (fun f j => if f j then (1 : ℝ) else 0)).card = 2 ^ d := by
  have hinj : Set.InjOn
      (fun f : Fin d → Bool => fun j => if f j then (1 : ℝ) else 0)
      ((Finset.univ : Finset (Fin d → Bool)) : Set (Fin d → Bool)) := by
    intro f _ g _ hfg
    funext j
    have hj := congrFun hfg j
    by_cases hf : f j <;> by_cases hg : g j <;> simp [hf, hg] at hj ⊢
  rw [Finset.card_image_of_injOn hinj, Finset.card_univ]
  simp

/-- Every point counted in `card_binary_cube` is a cube vertex. -/
theorem binary_mem_isVertex {d : ℕ} (f : Fin d → Bool) :
    IsVertex (cube d) (fun j => if f j then (1 : ℝ) else 0) := by
  apply binary_isVertex_cube
  intro j
  by_cases h : f j <;> simp [h]

/-- The origin is a vertex of the simplex. -/
theorem zero_isVertex_simplex (d : ℕ) : IsVertex (simplex d) 0 := by
  constructor
  · exact ⟨fun j => le_refl 0, by simp⟩
  · intro y z hy hz hmid
    have hy0 : y = 0 := by
      funext j
      have hj := congrFun hmid j
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
      show y j = 0
      linarith [hy.1 j, hz.1 j]
    have hz0 : z = 0 := by
      funext j
      have hj := congrFun hmid j
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
      show z j = 0
      linarith [hy.1 j, hz.1 j]
    exact ⟨hy0, hz0⟩

/-- A unit point is a vertex of the simplex. -/
theorem single_isVertex_simplex {d : ℕ} (i : Fin d) :
    IsVertex (simplex d) (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
  constructor
  · constructor
    · intro j
      by_cases h : j = i
      · subst h; simp
      · simp [Ne.symm h]
    · simp
  · intro y z hy hz hmid
    have hcoord : ∀ j, y j = (Pi.single i (1 : ℝ) : Fin d → ℝ) j ∧
        z j = (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
      intro j
      have hmidj : (Pi.single i (1 : ℝ) : Fin d → ℝ) j
          = (2 : ℝ)⁻¹ * (y j + z j) := by
        have := congrFun hmid j
        simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using this
      by_cases h : j = i
      · subst h
        simp only [Pi.single_eq_same] at hmidj ⊢
        have hyi : y j ≤ 1 := le_trans
          (Finset.single_le_sum (fun k _ => hy.1 k) (Finset.mem_univ j)) hy.2
        have hzi : z j ≤ 1 := le_trans
          (Finset.single_le_sum (fun k _ => hz.1 k) (Finset.mem_univ j)) hz.2
        constructor <;> linarith
      · have hsingle : (Pi.single i (1 : ℝ) : Fin d → ℝ) j = 0 := by
          simp [Ne.symm h]
        rw [hsingle] at hmidj ⊢
        constructor <;> linarith [hy.1 j, hz.1 j]
    exact ⟨funext fun j => (hcoord j).1, funext fun j => (hcoord j).2⟩

/-- The candidate bases -- `d`-subsets of `m` constraints --
number exactly `Nat.choose m d`. -/
theorem card_bases (m d : ℕ) :
    ((Finset.univ : Finset (Fin m)).powersetCard d).card
      = Nat.choose m d := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Feasible bases are at least as many as the vertices they
surject onto: degeneracy can only inflate the basis count. -/
theorem card_vertices_le_card_bases {α β : Type*} [DecidableEq β]
    (bases : Finset α) (vertices : Finset β) (f : α → β)
    (hf : ∀ v ∈ vertices, ∃ b ∈ bases, f b = v) :
    vertices.card ≤ bases.card := by
  calc vertices.card ≤ (bases.image f).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨b, hb, hfb⟩ := hf v hv
        exact Finset.mem_image.mpr ⟨b, hb, hfb⟩
    _ ≤ bases.card := Finset.card_image_le

/-- An enumeration listing each vertex at least once, with no
repeats, has length at least the vertex count. -/
theorem card_le_length_of_enumeration {β : Type*} [DecidableEq β]
    (vertices : Finset β) (l : List β) (hnodup : l.Nodup)
    (hcover : ∀ v ∈ vertices, v ∈ l) :
    vertices.card ≤ l.length := by
  have hsub : vertices ⊆ l.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (hcover v hv)
  calc vertices.card ≤ l.toFinset.card := Finset.card_le_card hsub
    _ = l.length := List.toFinset_card_of_nodup hnodup

/-- Scale arithmetic: basis enumeration `Nat.choose (2 * d) d`
already outgrows any fixed power of `d` along the cube family
in the weak sense that it is at least `2 ^ d`. -/
theorem two_pow_le_choose_two_mul (d : ℕ) :
    2 ^ d ≤ Nat.choose (2 * d) d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.choose (2 * (n + 1)) (n + 1)
        = Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [this, Nat.choose_succ_succ]
    have h2 : Nat.choose (2 * n) n ≤ Nat.choose (2 * n + 1) n :=
      Nat.choose_le_choose n (by omega)
    have h3 : Nat.choose (2 * n) n ≤ Nat.choose (2 * n + 1) (n + 1) := by
      have hsymm : Nat.choose (2 * n + 1) (n + 1)
          = Nat.choose (2 * n + 1) n := by
        rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
        congr 1
        omega
      rw [hsymm]; exact h2
    calc 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      _ ≤ Nat.choose (2 * n) n + Nat.choose (2 * n) n :=
          add_le_add ih ih
      _ ≤ Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) :=
          add_le_add h2 h3
      _ = Nat.choose (2 * (n + 1)) (n + 1) := h1.symm

/-- Output-polynomial scale window: the cube output `2 ^ d`
against its `2 * d` constraints. -/
theorem scale_window (d : ℕ) : 2 * d ≤ 2 ^ d + 1 ∧ d ≤ 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    constructor
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; norm_num
      · have h3 : (2 : ℕ) ≤ 2 ^ n := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
    · omega

theorem main_subcase (d : ℕ) :
    ((Finset.univ : Finset (Fin d → Bool)).image
        (fun f j => if f j then (1 : ℝ) else 0)).card = 2 ^ d
      ∧ 2 ^ d ≤ Nat.choose (2 * d) d
      ∧ IsVertex (simplex d) 0 :=
  ⟨card_binary_cube d, two_pow_le_choose_two_mul d,
    zero_isVertex_simplex d⟩

#print axioms feas_convex
#print axioms feas_midpoint
#print axioms feas_add_constraint_le
#print axioms feas_redundant
#print axioms feas_smul
#print axioms vertex_midpoint_eq
#print axioms binary_isVertex_cube
#print axioms card_binary_cube
#print axioms binary_mem_isVertex
#print axioms zero_isVertex_simplex
#print axioms single_isVertex_simplex
#print axioms card_bases
#print axioms card_vertices_le_card_bases
#print axioms card_le_length_of_enumeration
#print axioms two_pow_le_choose_two_mul
#print axioms scale_window
#print axioms main_subcase

end VertexEnumSubcases
