import Mathlib.Tactic

/-!
# Transitive cellular automata and mixing — subcases (explicitly non-progress)

Stated problem: are transitive cellular automata always mixing?

This file uses its own explicit definitions.  It is **not** claimed as a
proof of the posed target: no general implication from transitivity to
mixing for cellular automata on the full shift, and no
transitive-but-not-mixing cellular automaton, is proved here.

Genuine attempt (side probes, not formalised): all 256 binary radius-1
rules on rings of length at most 7 have no transitive example for ring
length at least 2 (finite discrete mixing is impossible with at least two
states, proved below), and 2000 random radius-2 rules on each ring of
length 4, 5, 6 gave no transitive example.  Cylinder reachability on
`ℤ → Bool` was checked exactly for windows of radius 1 and 2 and times
up to 7: the shift, complement-shift, rules 90, 150 and 30 reach every
pattern pair at all large checked times, while the pointwise complement
and rules 108, 201, 250 already fail at radius 1.  No
transitive-but-not-mixing candidate was found.

Proved here: mixing implies transitivity, both for arbitrary sets and
for cylinders; discrete mixing is impossible on a type with two distinct
points; a cyclic successor map is transitive; identity and constant maps
are not transitive when two distinct points exist; mixing is preserved
under positive iterates; the shift and the complement-shift on
`ℤ → Bool` are cylinder-mixing; the identity and pointwise complement
are not cylinder-transitive; and a radius-1 cellular automaton commutes
with the shift and its `t`-th iterate at a cell depends only on the
window of radius `t` around that cell.
-/

namespace CaMixing

/-- Topological transitivity, stated for arbitrary sets. -/
def Transitive {α : Type*} (F : α → α) : Prop :=
  ∀ U V : Set α, U.Nonempty → V.Nonempty →
    ∃ t : ℕ, ∃ x ∈ U, F^[t] x ∈ V

/-- Topological mixing, stated for arbitrary sets. -/
def Mixing {α : Type*} (F : α → α) : Prop :=
  ∀ U V : Set α, U.Nonempty → V.Nonempty →
    ∃ T : ℕ, ∀ t ≥ T, ∃ x ∈ U, F^[t] x ∈ V

theorem transitive_of_mixing {α : Type*} {F : α → α} (h : Mixing F) :
    Transitive F := by
  intro U V hU hV
  obtain ⟨T, hT⟩ := h U V hU hV
  obtain ⟨x, hxU, hxV⟩ := hT T le_rfl
  exact ⟨T, x, hxU, hxV⟩

/-- Discrete mixing is impossible once there are two distinct points:
singleton sets are allowed in the definition above. -/
theorem not_mixing_of_two_points {α : Type*} {F : α → α}
    {y₁ y₂ : α} (hy : y₁ ≠ y₂) : ¬ Mixing F := by
  intro h
  obtain ⟨x, -⟩ : ({y₁} : Set α).Nonempty := ⟨y₁, rfl⟩
  obtain ⟨T₁, hT₁⟩ := h {y₁} {y₁} ⟨y₁, rfl⟩ ⟨y₁, rfl⟩
  obtain ⟨T₂, hT₂⟩ := h {y₁} {y₂} ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
  obtain ⟨x₁, hx₁, h₁⟩ := hT₁ (max T₁ T₂) (le_max_left _ _)
  obtain ⟨x₂, hx₂, h₂⟩ := hT₂ (max T₁ T₂) (le_max_right _ _)
  simp only [Set.mem_singleton_iff] at hx₁ hx₂ h₁ h₂
  rw [hx₁] at h₁
  rw [hx₂] at h₂
  exact hy (h₁.symm.trans h₂)

theorem mixing_iterate {α : Type*} {F : α → α} (h : Mixing F)
    {k : ℕ} (hk : 0 < k) : Mixing (F^[k]) := by
  intro U V hU hV
  obtain ⟨T, hT⟩ := h U V hU hV
  refine ⟨T, fun t ht => ?_⟩
  have hkt : T ≤ k * t := le_trans ht (Nat.le_mul_of_pos_left t hk)
  obtain ⟨x, hxU, hxV⟩ := hT (k * t) hkt
  refine ⟨x, hxU, ?_⟩
  rwa [← Function.iterate_mul]

theorem iterate_succ_zmod {n : ℕ} (t : ℕ) (x : ZMod n) :
    (fun y : ZMod n => y + 1)^[t] x = x + t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      push_cast
      ring

/-- A cyclic successor map is transitive (but, by
`not_mixing_of_two_points`, not mixing when it has two distinct points). -/
theorem transitive_succ_zmod {n : ℕ} [NeZero n] :
    Transitive (fun y : ZMod n => y + 1) := by
  intro U V hU hV
  obtain ⟨x, hxU⟩ := hU
  obtain ⟨y, hyV⟩ := hV
  refine ⟨(y - x).val, x, hxU, ?_⟩
  rw [iterate_succ_zmod]
  have : ((y - x).val : ZMod n) = y - x := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [this, show x + (y - x) = y by abel]
  exact hyV

theorem not_transitive_id_of_two_points {α : Type*} {y₁ y₂ : α}
    (hy : y₁ ≠ y₂) : ¬ Transitive (id : α → α) := by
  intro h
  obtain ⟨t, x, hx, hxt⟩ := h {y₁} {y₂} ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
  simp only [Set.mem_singleton_iff] at hx hxt
  rw [Function.iterate_id] at hxt
  exact hy (hx.symm.trans hxt)

theorem not_transitive_const_of_two_points {α : Type*} {c y : α}
    (hy : c ≠ y) : ¬ Transitive (fun _ : α => c) := by
  intro h
  obtain ⟨t, x, hx, hxt⟩ := h {c} {y} ⟨c, rfl⟩ ⟨y, rfl⟩
  simp only [Set.mem_singleton_iff] at hx hxt
  cases t with
  | zero => exact hy (hx.symm.trans hxt)
  | succ t =>
      rw [Function.iterate_succ_apply'] at hxt
      exact hy hxt

/-- A cylinder in the full shift `ℤ → Bool`. -/
def Cyl (S : Finset ℤ) (a : ℤ → Bool) : Set (ℤ → Bool) :=
  {x | ∀ i ∈ S, x i = a i}

/-- Transitivity tested on cylinders. -/
def CylTransitive (F : (ℤ → Bool) → (ℤ → Bool)) : Prop :=
  ∀ (S T : Finset ℤ) (a b : ℤ → Bool),
    ∃ t : ℕ, ∃ x ∈ Cyl S a, F^[t] x ∈ Cyl T b

/-- Mixing tested on cylinders. -/
def CylMixing (F : (ℤ → Bool) → (ℤ → Bool)) : Prop :=
  ∀ (S T : Finset ℤ) (a b : ℤ → Bool),
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∃ x ∈ Cyl S a, F^[t] x ∈ Cyl T b

theorem cylTransitive_of_cylMixing {F : (ℤ → Bool) → (ℤ → Bool)}
    (h : CylMixing F) : CylTransitive F := by
  intro S T a b
  obtain ⟨T₀, hT₀⟩ := h S T a b
  obtain ⟨x, hxS, hxT⟩ := hT₀ T₀ le_rfl
  exact ⟨T₀, x, hxS, hxT⟩

/-- The shift on configurations. -/
def shift (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + 1)

theorem iterate_shift (t : ℕ) (x : ℤ → Bool) (i : ℤ) :
    shift^[t] x i = x (i + t) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      simp only [shift]
      rw [ih]
      congr 1
      push_cast
      ring

/-- A bound separating two finite windows after a large shift. -/
theorem exists_bound_disjoint (S T : Finset ℤ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ i ∈ S, ∀ j ∈ T, i ≠ j + t := by
  classical
  set K : ℤ := (S.sum fun s => |s|) + (T.sum fun u => |u|) with hK
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt K
  refine ⟨T₀, fun t ht i hi j hj hij => ?_⟩
  have hi' : |i| ≤ S.sum fun s => |s| :=
    Finset.single_le_sum (fun s _ => abs_nonneg s) hi
  have hj' : |j| ≤ T.sum fun u => |u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg u) hj
  have ht' : K < (t : ℤ) := lt_of_lt_of_le hT₀ (by exact_mod_cast ht)
  have hle : i - j ≤ K := by
    calc i - j ≤ |i| + |j| := by
          have h1 := le_abs_self i
          have h2 := neg_le_abs j
          omega
      _ ≤ K := by rw [hK]; omega
  have : (t : ℤ) ≤ K := by omega
  omega

theorem shift_cylMixing : CylMixing shift := by
  intro S T a b
  obtain ⟨T₀, hT₀⟩ := exists_bound_disjoint S T
  refine ⟨T₀, fun t ht => ?_⟩
  classical
  refine ⟨fun i => if i ∈ S then a i
    else if i - t ∈ T then b (i - t) else false, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro j hj
    rw [iterate_shift]
    have hdisj : j + t ∉ S := by
      intro hmem
      exact hT₀ t ht (j + t) hmem j hj (by ring)
    simp [hdisj, hj]

/-- The complement-shift cellular automaton. -/
def compShift (x : ℤ → Bool) : ℤ → Bool := fun i => !(x (i + 1))

theorem iterate_compShift (t : ℕ) (x : ℤ → Bool) (i : ℤ) :
    compShift^[t] x i = if Even t then x (i + t) else !(x (i + t)) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      simp only [compShift]
      rw [ih]
      by_cases he : Even t
      · have hne : ¬ Even (t + 1) := by
          rw [Nat.even_add_one]
          simp [he]
        simp only [he, hne, ↓reduceIte]
        rw [show i + 1 + (t : ℤ) = i + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
      · have he' : Even (t + 1) := by
          rw [Nat.even_add_one]
          simp [he]
        simp only [he, he', ↓reduceIte, Bool.not_not]
        rw [show i + 1 + (t : ℤ) = i + ((t + 1 : ℕ) : ℤ) by push_cast; ring]

theorem compShift_cylMixing : CylMixing compShift := by
  intro S T a b
  obtain ⟨T₀, hT₀⟩ := exists_bound_disjoint S T
  refine ⟨T₀, fun t ht => ?_⟩
  classical
  refine ⟨fun i => if i ∈ S then a i
    else if i - t ∈ T then (if Even t then b (i - t) else !(b (i - t)))
    else false, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro j hj
    rw [iterate_compShift]
    have hdisj : j + t ∉ S := by
      intro hmem
      exact hT₀ t ht (j + t) hmem j hj (by ring)
    by_cases he : Even t <;> simp [hdisj, hj, he]

theorem not_cylTransitive_id : ¬ CylTransitive id := by
  intro h
  obtain ⟨t, x, hxS, hxT⟩ :=
    h {0} {0} (fun _ => false) (fun _ => true)
  rw [Function.iterate_id] at hxT
  have h0 := hxS 0 (by simp)
  have h1 := hxT 0 (by simp)
  simp only [id_eq] at h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- The pointwise complement cellular automaton. -/
def compl (x : ℤ → Bool) : ℤ → Bool := fun i => !(x i)

theorem iterate_compl (t : ℕ) (x : ℤ → Bool) (i : ℤ) :
    compl^[t] x i = if Even t then x i else !(x i) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      simp only [compl]
      rw [ih]
      by_cases he : Even t
      · have hne : ¬ Even (t + 1) := by
          rw [Nat.even_add_one]
          simp [he]
        simp [he, hne]
      · have he' : Even (t + 1) := by
          rw [Nat.even_add_one]
          simp [he]
        simp [he, he']

theorem not_cylTransitive_compl : ¬ CylTransitive compl := by
  intro h
  obtain ⟨t, x, hxS, hxT⟩ :=
    h {0, 1} {0, 1} (fun _ => false)
      (fun i => if i = 0 then false else true)
  have hx0 : x 0 = false := hxS 0 (by simp)
  have hx1 : x 1 = false := hxS 1 (by simp)
  have h0 := hxT 0 (by simp)
  have h1 := hxT 1 (by simp)
  rw [iterate_compl] at h0 h1
  by_cases he : Even t <;> simp [he, hx0, hx1] at h0 h1

/-- A radius-1 cellular automaton from a local rule. -/
def ca (f : Bool → Bool → Bool → Bool) (x : ℤ → Bool) : ℤ → Bool :=
  fun i => f (x (i - 1)) (x i) (x (i + 1))

theorem ca_shift_commute (f : Bool → Bool → Bool → Bool) (x : ℤ → Bool) :
    ca f (shift x) = shift (ca f x) := by
  funext i
  simp only [ca, shift, show i - 1 + 1 = i by ring,
    show i + 1 - 1 = i by ring]

/-- Locality: the `t`-th iterate at a cell depends only on the window of
radius `t` around that cell. -/
theorem ca_iterate_local (f : Bool → Bool → Bool → Bool) (t : ℕ)
    {x y : ℤ → Bool} {i : ℤ}
    (h : ∀ j : ℤ, |j - i| ≤ t → x j = y j) :
    (ca f)^[t] x i = (ca f)^[t] y i := by
  induction t generalizing i with
  | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact h i (by simp)
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [ca]
      have key : ∀ d : ℤ, |d| ≤ 1 →
          (ca f)^[t] x (i + d) = (ca f)^[t] y (i + d) := by
        intro d hd
        apply ih
        intro j hj
        apply h
        have h1 : |j - i| ≤ |j - (i + d)| + |d| := by
          have := abs_sub (j - (i + d)) (-d)
          simp only [sub_neg_eq_add] at this
          have heq : j - (i + d) + d = j - i := by ring
          rw [heq] at this
          have hd' : |(-d : ℤ)| = |d| := abs_neg d
          omega
        push_cast at hj ⊢
        omega
      have e1 := key (-1) (by norm_num)
      have e2 := key 0 (by norm_num)
      have e3 := key 1 (by norm_num)
      simp only [add_zero] at e2
      rw [show i - 1 = i + (-1) by ring, e1, e2, e3]

theorem main_subcase :
    (∀ {α : Type*} {F : α → α}, Mixing F → Transitive F) ∧
    CylMixing shift ∧ CylMixing compShift ∧
    ¬ CylTransitive id ∧ ¬ CylTransitive compl := by
  exact ⟨fun h => transitive_of_mixing h, shift_cylMixing,
    compShift_cylMixing, not_cylTransitive_id, not_cylTransitive_compl⟩

#print axioms transitive_of_mixing
#print axioms not_mixing_of_two_points
#print axioms mixing_iterate
#print axioms transitive_succ_zmod
#print axioms shift_cylMixing
#print axioms compShift_cylMixing
#print axioms not_cylTransitive_compl
#print axioms ca_shift_commute
#print axioms ca_iterate_local
#print axioms main_subcase

end CaMixing
