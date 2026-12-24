import Mathlib.Tactic

/-!
# decision-tree-vs-degree — subcases (explicitly non-progress)

The posed target is whether deterministic query complexity
`D(f)` is at most a constant times `deg(f)^2` for every
Boolean function.  Nothing here improves the known cubic
upper bound or the quadratic lower-bound separation.

This file uses its own explicit definitions below and is
**not** claimed as a proof of the posed target under any
upstream definitions.

Proved here, explicitly non-progress:
* invariance of a query tree's output under changes to
  coordinates not queried on the input's path
  (`eval_eq_of_agree_on_path`);
* sensitivity at an input is at most the depth of any
  query tree computing the function
  (`card_sensitive_le_depth`);
* constant functions have a depth-0 tree and dictators a
  depth-1 tree (`eval_leaf`, `eval_dictator`);
* an affine-representable two-variable Boolean function
  (the degree-at-most-1 case in two variables) depends on
  at most one coordinate (`affine_two_depends_one`).
-/

namespace DecisionTreeDegreeSubcases

/-- A deterministic query tree on `n` Boolean coordinates.
At `node i l r`, coordinate `i` is queried; `false` goes
left, `true` goes right. -/
inductive QTree (n : ℕ) where
  | leaf : Bool → QTree n
  | node : Fin n → QTree n → QTree n → QTree n

namespace QTree

variable {n : ℕ}

/-- Evaluate a query tree on an input. -/
def eval : QTree n → (Fin n → Bool) → Bool
  | leaf b, _ => b
  | node i l r, x => match x i with
      | true => eval r x
      | false => eval l x

/-- Depth of a query tree (longest root-to-leaf path). -/
def depth : QTree n → ℕ
  | leaf _ => 0
  | node _ l r => 1 + max (depth l) (depth r)

/-- Coordinates queried on the path taken by an input. -/
def path : QTree n → (Fin n → Bool) → List (Fin n)
  | leaf _, _ => []
  | node i l r, x => i :: match x i with
      | true => path r x
      | false => path l x

theorem eval_leaf (b : Bool) (x : Fin n → Bool) :
    eval (leaf b) x = b := rfl

/-- Changing coordinates not queried on the path taken by
`x` does not change the output. -/
theorem eval_eq_of_agree_on_path (t : QTree n)
    (x y : Fin n → Bool)
    (h : ∀ i ∈ path t x, y i = x i) :
    eval t y = eval t x := by
  induction t generalizing x y with
  | leaf b => rfl
  | node i l r ihl ihr =>
      have hi : y i = x i := h i (by simp [path])
      by_cases hx : x i = true
      · have hy : y i = true := by rw [hi, hx]
        simp only [eval, hx, hy]
        exact ihr x y (fun j hj => h j (by
          simp only [path, hx, List.mem_cons]
          exact Or.inr hj))
      · have hxf : x i = false := Bool.eq_false_iff.mpr hx
        have hyf : y i = false := by rw [hi, hxf]
        simp only [eval, hxf, hyf]
        exact ihl x y (fun j hj => h j (by
          simp only [path, hxf, List.mem_cons]
          exact Or.inr hj))

theorem path_length_le_depth (t : QTree n) (x : Fin n → Bool) :
    (path t x).length ≤ depth t := by
  induction t generalizing x with
  | leaf b => simp [path, depth]
  | node i l r ihl ihr =>
      by_cases hx : x i = true
      · simp only [path, hx, List.length_cons, depth]
        have := ihr x
        omega
      · have hxf : x i = false := Bool.eq_false_iff.mpr hx
        simp only [path, hxf, List.length_cons, depth]
        have := ihl x
        omega

/-- The dictator tree querying coordinate `i` once. -/
def dictator (i : Fin n) : QTree n := node i (leaf false) (leaf true)

theorem eval_dictator (i : Fin n) (x : Fin n → Bool) :
    eval (dictator i) x = x i := by
  by_cases hx : x i = true
  · simp [dictator, eval, hx]
  · have hxf : x i = false := Bool.eq_false_iff.mpr hx
    simp [dictator, eval, hxf]

theorem depth_dictator (i : Fin n) : depth (dictator i) = 1 := rfl

end QTree

variable {n : ℕ}

/-- Coordinates at which `f` is sensitive at input `x`:
flipping that coordinate alone changes the output. -/
def sensitive (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i =>
    f (Function.update x i (!x i)) ≠ f x)

/-- Every sensitive coordinate must be queried on the path
taken by `x` in any tree computing `f`. -/
theorem sensitive_subset_path (t : QTree n)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (h : ∀ z, t.eval z = f z) :
    sensitive f x ⊆ (t.path x).toFinset := by
  intro i hi
  simp only [sensitive, Finset.mem_filter, Finset.mem_univ,
    true_and] at hi
  by_contra hnot
  rw [List.mem_toFinset] at hnot
  have hagree : ∀ j ∈ t.path x,
      Function.update x i (!x i) j = x j := by
    intro j hj
    rw [Function.update_of_ne]
    exact fun hji => hnot (hji ▸ hj)
  have := t.eval_eq_of_agree_on_path x
    (Function.update x i (!x i)) hagree
  rw [h, h] at this
  exact hi this

/-- Sensitivity at any input is at most the depth of any
query tree computing `f`. -/
theorem card_sensitive_le_depth (t : QTree n)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (h : ∀ z, t.eval z = f z) :
    (sensitive f x).card ≤ t.depth :=
  le_trans
    (le_trans (Finset.card_le_card
      (sensitive_subset_path t f x h))
      (List.toFinset_card_le _))
    (t.path_length_le_depth x)

/-- An affine-representable two-variable Boolean function
depends on at most one coordinate: either it ignores the
second coordinate, or it ignores the first.  This is the
degree-at-most-1 case in two variables. -/
theorem affine_two_depends_one (f : Bool → Bool → Bool)
    (h : ∃ c a b : ℝ, ∀ u v : Bool,
      (if f u v then (1 : ℝ) else 0) =
        c + a * (if u then 1 else 0) + b * (if v then 1 else 0)) :
    (∀ u v v', f u v = f u v') ∨ (∀ u u' v, f u v = f u' v) := by
  obtain ⟨c, a, b, hf⟩ := h
  by_cases hb : b = 0
  · left
    intro u v v'
    have h1 := hf u v
    have h2 := hf u v'
    rw [hb] at h1 h2
    simp only [zero_mul, add_zero] at h1 h2
    have heq : (if f u v then (1 : ℝ) else 0) =
        (if f u v' then (1 : ℝ) else 0) := h1.trans h2.symm
    by_cases hfu : f u v = true <;> by_cases hfu' : f u v' = true
    · rw [hfu, hfu']
    · rw [hfu, Bool.eq_false_iff.mpr hfu'] at heq
      norm_num at heq
    · rw [Bool.eq_false_iff.mpr hfu, hfu'] at heq
      norm_num at heq
    · rw [Bool.eq_false_iff.mpr hfu, Bool.eq_false_iff.mpr hfu']
  by_cases ha : a = 0
  · right
    intro u u' v
    have h1 := hf u v
    have h2 := hf u' v
    rw [ha] at h1 h2
    simp only [zero_mul, add_zero] at h1 h2
    have heq : (if f u v then (1 : ℝ) else 0) =
        (if f u' v then (1 : ℝ) else 0) := h1.trans h2.symm
    by_cases hfu : f u v = true <;> by_cases hfu' : f u' v = true
    · rw [hfu, hfu']
    · rw [hfu, Bool.eq_false_iff.mpr hfu'] at heq
      norm_num at heq
    · rw [Bool.eq_false_iff.mpr hfu, hfu'] at heq
      norm_num at heq
    · rw [Bool.eq_false_iff.mpr hfu, Bool.eq_false_iff.mpr hfu']
  exfalso
  have h00 := hf false false
  have h10 := hf true false
  have h01 := hf false true
  have h11 := hf true true
  simp only [Bool.false_eq_true, if_false, if_true, mul_zero,
    mul_one, add_zero] at h00 h10 h01 h11
  have val : ∀ p q : Bool,
      (if f p q then (1 : ℝ) else 0) = 0 ∨
        (if f p q then (1 : ℝ) else 0) = 1 := by
    intro p q
    by_cases hfpq : f p q <;> simp [hfpq]
  rcases val false false with e00 | e00 <;>
    rcases val true false with e10 | e10 <;>
    rcases val false true with e01 | e01 <;>
    rcases val true true with e11 | e11 <;>
    rw [e00] at h00 <;> rw [e10] at h10 <;>
    rw [e01] at h01 <;> rw [e11] at h11 <;>
    first
      | (apply ha; linarith)
      | (apply hb; linarith)

/-- Combined subcase statement. -/
theorem main_subcase :
    (∀ (t : QTree n) (f : (Fin n → Bool) → Bool)
      (x : Fin n → Bool), (∀ z, t.eval z = f z) →
      (sensitive f x).card ≤ t.depth) ∧
    (∀ f : Bool → Bool → Bool,
      (∃ c a b : ℝ, ∀ u v : Bool,
        (if f u v then (1 : ℝ) else 0) =
          c + a * (if u then 1 else 0) +
            b * (if v then 1 else 0)) →
      (∀ u v v', f u v = f u v') ∨
        (∀ u u' v, f u v = f u' v)) :=
  ⟨fun t f x h => card_sensitive_le_depth t f x h,
    fun f h => affine_two_depends_one f h⟩

#print axioms QTree.eval_eq_of_agree_on_path
#print axioms card_sensitive_le_depth
#print axioms QTree.eval_dictator
#print axioms affine_two_depends_one
#print axioms main_subcase

end DecisionTreeDegreeSubcases
