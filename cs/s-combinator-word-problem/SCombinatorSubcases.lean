import Mathlib.Tactic

/-!
# s-combinator-word-problem — subcases (explicitly non-progress)

Stated problem: S-terms are binary trees whose leaves are all the
constant `S`; one rewrite step replaces a subterm `S x y z` anywhere
by `x z (y z)`; two S-terms are convertible if connected by a finite
chain of forward/backward steps.  Is convertibility of closed
S-terms decidable?  (Barendregt 1975; normalisation is decidable by
Waldmann, convertibility is open.)  This file uses its own explicit
definitions and is **not** claimed as a proof of the posed target;
the general decidability question is untouched.

Genuine attempt (double thinking time): exhaustive small-term
rewrite/convertibility search and random reduction experiments
(side probes, summarised in the evidence README), plus the
parallel-reduction confluence argument formalised below.  The
confluence results settle convertibility whenever both terms
normalise (normal forms are unique), but say nothing about pairs
of non-normalising terms, which is where the open problem lives.

Proved here, explicitly non-progress for the posed target:
leaf-count monotonicity of a step, the normal-form classification,
parallel-reduction diamond, confluence, uniqueness of normal
forms, `S` not convertible to `S S`, and convertibility of two
normalising terms iff their normal forms agree.
-/

namespace SCombinator

/-- S-terms: binary trees with every leaf the constant `S`. -/
inductive Term where
  | S : Term
  | app : Term → Term → Term
deriving DecidableEq, Repr

open Term

/-- Number of `S` leaves. -/
def leaves : Term → ℕ
  | .S => 1
  | .app a b => leaves a + leaves b

theorem leaves_pos (t : Term) : 0 < leaves t := by
  induction t with
  | S => simp [leaves]
  | app a b iha _ => simp [leaves]; omega

/-- One rewrite step: contract `S x y z` to `x z (y z)` anywhere. -/
inductive Step : Term → Term → Prop where
  | root (x y z : Term) :
      Step (app (app (app S x) y) z) (app (app x z) (app y z))
  | left {a a' b : Term} : Step a a' → Step (app a b) (app a' b)
  | right {a b b' : Term} : Step b b' → Step (app a b) (app a b')

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | trans {a b c : Term} : Step a b → Steps b c → Steps a c

/-- Convertibility: finite chain of forward/backward steps. -/
inductive Conv : Term → Term → Prop where
  | refl (t : Term) : Conv t t
  | step {a b : Term} : Step a b → Conv a b
  | symm {a b : Term} : Conv a b → Conv b a
  | trans {a b c : Term} : Conv a b → Conv b c → Conv a c

theorem steps_trans {a b c : Term} (h₁ : Steps a b) (h₂ : Steps b c) :
    Steps a c := by
  induction h₁ with
  | refl => exact h₂
  | trans h _ ih => exact Steps.trans h (ih h₂)

theorem steps_single {a b : Term} (h : Step a b) : Steps a b :=
  Steps.trans h (Steps.refl b)

theorem steps_left {a a' b : Term} (h : Steps a a') :
    Steps (app a b) (app a' b) := by
  induction h with
  | refl => exact Steps.refl _
  | trans h _ ih => exact Steps.trans (Step.left h) ih

theorem steps_right {a b b' : Term} (h : Steps b b') :
    Steps (app a b) (app a b') := by
  induction h with
  | refl => exact Steps.refl _
  | trans h _ ih => exact Steps.trans (Step.right h) ih

theorem conv_of_steps {a b : Term} (h : Steps a b) : Conv a b := by
  induction h with
  | refl => exact Conv.refl _
  | trans h _ ih => exact Conv.trans (Conv.step h) ih

/-- A step never decreases the leaf count; precisely, the increase
is `leaves z - 1` where `z` is the duplicated third argument. -/
theorem step_leaves {a b : Term} (h : Step a b) :
    ∃ z, leaves b + 1 = leaves a + leaves z := by
  induction h with
  | root x y z => exact ⟨z, by simp [leaves]; omega⟩
  | left _ ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨z, by simp [leaves]; omega⟩
  | right _ ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨z, by simp [leaves]; omega⟩

theorem step_leaves_mono {a b : Term} (h : Step a b) :
    leaves a ≤ leaves b := by
  obtain ⟨z, hz⟩ := step_leaves h
  have := leaves_pos z
  omega

theorem steps_leaves_mono {a b : Term} (h : Steps a b) :
    leaves a ≤ leaves b := by
  induction h with
  | refl => exact le_rfl
  | trans h _ ih => exact le_trans (step_leaves_mono h) ih

/-- Normal form: no step applies. -/
def Normal (t : Term) : Prop := ∀ u, ¬ Step t u

theorem normal_S : Normal S := by
  intro u h; cases h

theorem not_normal_redex (x y z : Term) :
    ¬ Normal (app (app (app S x) y) z) := fun h =>
  h _ (Step.root x y z)

theorem normal_app_S {x : Term} (hx : Normal x) : Normal (app S x) := by
  intro u h
  cases h with
  | left h => cases h
  | right h => exact hx _ h

theorem normal_app_app_S {x y : Term} (hx : Normal x) (hy : Normal y) :
    Normal (app (app S x) y) := by
  intro u h
  cases h with
  | left h =>
      cases h with
      | left h => cases h
      | right h => exact hx _ h
  | right h => exact hy _ h

/-- Normal-form classification: a normal S-term is `S`, `S x`, or
`S x y` with normal arguments (the head spine has at most two
arguments). -/
theorem normal_classify {t : Term} (ht : Normal t) :
    t = S ∨ (∃ x, t = app S x ∧ Normal x) ∨
      (∃ x y, t = app (app S x) y ∧ Normal x ∧ Normal y) := by
  induction t with
  | S => exact Or.inl rfl
  | app a b iha _ =>
      have ha : Normal a := fun u h => ht _ (Step.left h)
      have hb : Normal b := fun u h => ht _ (Step.right h)
      rcases iha ha with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, -, -⟩
      · exact Or.inr (Or.inl ⟨b, rfl, hb⟩)
      · exact Or.inr (Or.inr ⟨x, b, rfl, hx, hb⟩)
      · exact absurd ht (not_normal_redex x y b)

/-- Parallel reduction: contract any set of redexes present in the
term simultaneously (Tait–Martin-Löf). -/
inductive Par : Term → Term → Prop where
  | refl (t : Term) : Par t t
  | root {x x' y y' z z' : Term} :
      Par x x' → Par y y' → Par z z' →
      Par (app (app (app S x) y) z) (app (app x' z') (app y' z'))
  | app {a a' b b' : Term} :
      Par a a' → Par b b' → Par (app a b) (app a' b')

theorem par_S {u : Term} (h : Par S u) : u = S := by
  cases h with
  | refl => rfl

theorem par_app_S {x u : Term} (h : Par (app S x) u) :
    ∃ x', u = app S x' ∧ Par x x' := by
  cases h with
  | refl => exact ⟨x, rfl, Par.refl x⟩
  | app ha hb =>
      rw [par_S ha]
      exact ⟨_, rfl, hb⟩

theorem par_app_app_S {x y u : Term} (h : Par (app (app S x) y) u) :
    ∃ x' y', u = app (app S x') y' ∧ Par x x' ∧ Par y y' := by
  cases h with
  | refl => exact ⟨x, y, rfl, Par.refl x, Par.refl y⟩
  | app ha hb =>
      obtain ⟨x', rfl, hx⟩ := par_app_S ha
      exact ⟨x', _, rfl, hx, hb⟩

/-- Diamond property of parallel reduction. -/
theorem par_diamond {t u v : Term} (hu : Par t u) (hv : Par t v) :
    ∃ w, Par u w ∧ Par v w := by
  induction hu generalizing v with
  | refl t => exact ⟨v, hv, Par.refl v⟩
  | root hx hy hz ihx ihy ihz =>
      cases hv with
      | refl => exact ⟨_, Par.refl _, Par.root hx hy hz⟩
      | root hx' hy' hz' =>
          obtain ⟨x'', h1, h2⟩ := ihx hx'
          obtain ⟨y'', h3, h4⟩ := ihy hy'
          obtain ⟨z'', h5, h6⟩ := ihz hz'
          exact ⟨app (app x'' z'') (app y'' z''),
            Par.app (Par.app h1 h5) (Par.app h3 h5),
            Par.app (Par.app h2 h6) (Par.app h4 h6)⟩
      | app ha hb =>
          obtain ⟨x', y', rfl, hx', hy'⟩ := par_app_app_S ha
          obtain ⟨x'', h1, h2⟩ := ihx hx'
          obtain ⟨y'', h3, h4⟩ := ihy hy'
          obtain ⟨z'', h5, h6⟩ := ihz hb
          exact ⟨app (app x'' z'') (app y'' z''),
            Par.app (Par.app h1 h5) (Par.app h3 h5),
            Par.root h2 h4 h6⟩
  | app ha hb iha ihb =>
      cases hv with
      | refl => exact ⟨_, Par.refl _, Par.app ha hb⟩
      | app ha' hb' =>
          obtain ⟨w₁, h1, h2⟩ := iha ha'
          obtain ⟨w₂, h3, h4⟩ := ihb hb'
          exact ⟨app w₁ w₂, Par.app h1 h3, Par.app h2 h4⟩
      | root hx hy hz =>
          -- here `a = app (app S x) y` and `b = z` by unification;
          -- classify the parallel reduct of `a`, and join the two
          -- reducts of `a` using the induction hypothesis `iha`
          obtain ⟨x', y', rfl, hx', hy'⟩ := par_app_app_S ha
          obtain ⟨wₐ, hwa₁, hwa₂⟩ :=
            iha (Par.app (Par.app (Par.refl S) hx) hy)
          obtain ⟨x'', y'', rfl, hx'', hy''⟩ := par_app_app_S hwa₂
          obtain ⟨x''', y''', hform, hx''', hy'''⟩ :=
            par_app_app_S hwa₁
          cases hform
          obtain ⟨z'', h5, h6⟩ := ihb hz
          exact ⟨app (app x'' z'') (app y'' z''),
            Par.root hx''' hy''' h5,
            Par.app (Par.app hx'' h6) (Par.app hy'' h6)⟩

theorem step_par {a b : Term} (h : Step a b) : Par a b := by
  induction h with
  | root x y z =>
      exact Par.root (Par.refl x) (Par.refl y) (Par.refl z)
  | left _ ih => exact Par.app ih (Par.refl _)
  | right _ ih => exact Par.app (Par.refl _) ih

theorem par_steps {a b : Term} (h : Par a b) : Steps a b := by
  induction h with
  | refl t => exact Steps.refl t
  | root _ _ _ ihx ihy ihz =>
      refine steps_trans ?_ (steps_single (Step.root _ _ _))
      refine steps_trans (steps_left (steps_left (steps_right ihx))) ?_
      refine steps_trans (steps_left (steps_right ihy)) ?_
      exact steps_right ihz
  | app _ _ iha ihb =>
      exact steps_trans (steps_left iha) (steps_right ihb)

/-- Confluence: two reducts of a term have a common reduct.
(Strip lemma for parallel reduction, then tiling.) -/
theorem par_strip {t u v : Term} (hu : Par t u) (hv : Steps t v) :
    ∃ w, Steps u w ∧ Par v w := by
  induction hv generalizing u with
  | refl => exact ⟨u, Steps.refl u, hu⟩
  | trans h _ ih =>
      obtain ⟨w, hw₁, hw₂⟩ := par_diamond hu (step_par h)
      obtain ⟨w', hw₃, hw₄⟩ := ih hw₂
      exact ⟨w', steps_trans (par_steps hw₁) hw₃, hw₄⟩

theorem confluence {t u v : Term} (hu : Steps t u) (hv : Steps t v) :
    ∃ w, Steps u w ∧ Steps v w := by
  induction hu generalizing v with
  | refl => exact ⟨v, hv, Steps.refl v⟩
  | trans h _ ih =>
      obtain ⟨w, hw₁, hw₂⟩ := par_strip (step_par h) hv
      obtain ⟨w', hw₃, hw₄⟩ := ih hw₁
      exact ⟨w', hw₃, steps_trans (par_steps hw₂) hw₄⟩

/-- Convertible terms have a common reduct. -/
theorem conv_common_reduct {a b : Term} (h : Conv a b) :
    ∃ w, Steps a w ∧ Steps b w := by
  induction h with
  | refl t => exact ⟨t, Steps.refl t, Steps.refl t⟩
  | step h => exact ⟨_, steps_single h, Steps.refl _⟩
  | symm _ ih =>
      obtain ⟨w, h1, h2⟩ := ih
      exact ⟨w, h2, h1⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨w₁, h1, h2⟩ := ih₁
      obtain ⟨w₂, h3, h4⟩ := ih₂
      obtain ⟨w, h5, h6⟩ := confluence h2 h3
      exact ⟨w, steps_trans h1 h5, steps_trans h4 h6⟩

theorem steps_eq_of_normal {a b : Term} (ha : Normal a)
    (h : Steps a b) : a = b := by
  cases h with
  | refl => rfl
  | trans h _ => exact absurd h (ha _)

/-- Uniqueness of normal forms: convertible normal terms are equal. -/
theorem normal_eq_of_conv {a b : Term} (ha : Normal a) (hb : Normal b)
    (h : Conv a b) : a = b := by
  obtain ⟨w, h1, h2⟩ := conv_common_reduct h
  rw [steps_eq_of_normal ha h1, steps_eq_of_normal hb h2]

/-- `S` is not convertible to `S S`. -/
theorem not_conv_S_app_S : ¬ Conv S (app S S) := by
  intro h
  have := normal_eq_of_conv normal_S (normal_app_S normal_S) h
  cases this

/-- Convertibility of two normalising terms is decided by their
normal forms: if `a` reduces to a normal `n` and `b` to a normal
`m`, then `a` and `b` are convertible iff `n = m`.  (The open
problem concerns pairs where at least one side does not normalise.) -/
theorem conv_iff_normal_eq {a b n m : Term}
    (ha : Steps a n) (hn : Normal n)
    (hb : Steps b m) (hm : Normal m) :
    Conv a b ↔ n = m := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := conv_common_reduct h
    obtain ⟨w₁, h3, h4⟩ := confluence ha h1
    have hnw : n = w₁ := steps_eq_of_normal hn h3
    obtain ⟨w₂, h5, h6⟩ := confluence hb h2
    have hmw : m = w₂ := steps_eq_of_normal hm h5
    obtain ⟨w₃, h7, h8⟩ := confluence (hnw ▸ h4) (hmw ▸ h6)
    have e1 : n = w₃ := steps_eq_of_normal hn h7
    have e2 : m = w₃ := steps_eq_of_normal hm h8
    rw [e1, e2]
  · intro h
    subst h
    exact Conv.trans (conv_of_steps ha) (Conv.symm (conv_of_steps hb))

/-- Explicit example: `S S S S` steps to `(S S) (S S)`, and
`S S S S S` steps to a term with strictly more leaves. -/
theorem example_step :
    Step (app (app (app S S) S) S) (app (app S S) (app S S)) :=
  Step.root S S S

theorem example_growth :
    leaves (app (app S (app S S)) (app S (app S S))) >
      leaves (app (app (app S S) S) (app S S)) := by
  decide

theorem main_subcase :
    (∀ a b : Term, Step a b → leaves a ≤ leaves b) ∧
    (∀ a b : Term, Normal a → Normal b → Conv a b → a = b) ∧
    ¬ Conv S (app S S) :=
  ⟨fun _ _ h => step_leaves_mono h,
   fun _ _ ha hb h => normal_eq_of_conv ha hb h,
   not_conv_S_app_S⟩

#print axioms step_leaves
#print axioms normal_classify
#print axioms par_diamond
#print axioms confluence
#print axioms conv_common_reduct
#print axioms normal_eq_of_conv
#print axioms not_conv_S_app_S
#print axioms conv_iff_normal_eq
#print axioms example_step
#print axioms example_growth
#print axioms main_subcase

end SCombinator

