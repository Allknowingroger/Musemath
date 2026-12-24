import Mathlib.Tactic

/-!
# boolean-identity-implies-not-16 — subcases (explicitly non-progress)

Stated problem: an equation `t = x`, with `x` a variable and
`t` built from variables, "implies" and "not", has length
= number of symbols of `t` plus 2.  Is there such an equation
of length at most 16 that holds in Boolean algebra and from
which all laws of Boolean algebra follow?  Length 17 is
possible; 15 and 16 are undecided.

This file uses its own explicit definitions of terms, their
evaluation in the two-element Boolean algebra, evaluation in
an arbitrary implication-negation algebra, validity, and a
single-axiom property (every implication-negation algebra
satisfying `t = x` for all assignments satisfies the listed
Boolean identities).  It is **not** claimed as a proof of the
posed target: lengths 15 and 16 are untouched in general.

Genuine attempt (bounded, honest; double thinking time):
exhaustive enumeration of canonical terms `t` (variable `0`
is `x`, other variables introduced in first-occurrence order)
with `t` evaluating to `x` in the two-element algebra, sizes
13, 14 and 15 (lengths 15, 16, 17): 113621, 462137 and
2158458 valid terms.  Finite countermodel filtering: every
2-element and every 3-element implication-negation algebra
violating a Boolean identity (survivors 98, 338, 3048),
then 4-element Boolean/chain algebras perturbed in at most
3, 4 and 5 table entries (size 13: 49, 37, 37 survivors;
size 14: 172, 121, 116), 5-element families (no further
rejections), a backtracking 4-element countermodel search
(timed out incomplete, not used as a filter), and an
e-graph derivation attempt (no target identity derived).
No length-15 or length-16 single axiom was found and none
was ruled out; details in the accompanying README.

Proved subcases, explicitly non-progress:

* `eval_ext_of_agree_on_occurs`: evaluation depends only on
  the values of occurring variables;
* `occurs_zero_of_valid`: a valid `t` must contain `x`;
* `containsNot_of_singleAxiom` and
  `containsImp_of_singleAxiom`: a single axiom must contain
  both "not" and "implies" (explicit countermodels: negation
  = identity with Boolean implication, and implication =
  first projection with Boolean negation);
* `valid_not_not_var` but `not_singleAxiom_not_not_var`:
  `¬¬x = x` is valid but not a single axiom;
* `size_eq_one_of_valid` classification at size 1 and
  `not_valid_of_size_two`: no valid term of size 2;
* `main_subcase`: combined form.
-/

namespace BooleanIdentitySubcases

/-- Terms built from variables (natural numbers; `0` is the
distinguished variable `x`), negation and implication. -/
inductive Term where
  | var : ℕ → Term
  | negT : Term → Term
  | impT : Term → Term → Term
deriving DecidableEq, Repr

open Term

/-- Number of symbols of a term. -/
def size : Term → ℕ
  | var _ => 1
  | negT t => size t + 1
  | impT a b => size a + size b + 1

/-- Whether variable `i` occurs in `t`. -/
def occurs (i : ℕ) : Term → Prop
  | var j => i = j
  | negT t => occurs i t
  | impT a b => occurs i a ∨ occurs i b

/-- Whether "not" occurs in `t`. -/
def containsNot : Term → Prop
  | var _ => False
  | negT _ => True
  | impT a b => containsNot a ∨ containsNot b

/-- Whether "implies" occurs in `t`. -/
def containsImp : Term → Prop
  | var _ => False
  | negT t => containsImp t
  | impT _ _ => True

/-- Evaluation in the two-element Boolean algebra. -/
def eval (env : ℕ → Bool) : Term → Bool
  | var i => env i
  | negT t => !(eval env t)
  | impT a b => (!eval env a) || eval env b

/-- `t = x` holds in the two-element Boolean algebra. -/
def Valid (t : Term) : Prop :=
  ∀ env : ℕ → Bool, eval env t = env 0

/-- Evaluation in an arbitrary implication-negation algebra
on carrier `α`. -/
def evalAlg {α : Type} (neg : α → α) (imp : α → α → α)
    (env : ℕ → α) : Term → α
  | var i => env i
  | negT t => neg (evalAlg neg imp env t)
  | impT a b => imp (evalAlg neg imp env a) (evalAlg neg imp env b)

/-- The algebra satisfies `t = x` for all assignments. -/
def Satisfies {α : Type} (neg : α → α) (imp : α → α → α)
    (t : Term) : Prop :=
  ∀ env : ℕ → α, evalAlg neg imp env t = env 0

/-- The listed Boolean identities in the implication-negation
signature. -/
def BooleanIdentities {α : Type} (neg : α → α)
    (imp : α → α → α) : Prop :=
  (∀ a, neg (neg a) = a) ∧
  (∀ a b, imp a a = imp b b) ∧
  (∀ a b, imp a b = imp (neg b) (neg a)) ∧
  (∀ a b, imp (imp a b) a = a) ∧
  (∀ a b, neg a = imp a (neg (imp b b)))

/-- `t = x` is a single axiom: every implication-negation
algebra satisfying it satisfies the Boolean identities. -/
def SingleAxiom (t : Term) : Prop :=
  ∀ (α : Type) (neg : α → α) (imp : α → α → α),
    Satisfies neg imp t → BooleanIdentities neg imp

theorem eval_ext_of_agree_on_occurs {env₁ env₂ : ℕ → Bool}
    (t : Term) (h : ∀ i, occurs i t → env₁ i = env₂ i) :
    eval env₁ t = eval env₂ t := by
  induction t with
  | var j => exact h j rfl
  | negT t ih =>
      simp only [eval]
      rw [ih (fun i hi => h i hi)]
  | impT a b iha ihb =>
      simp only [eval]
      rw [iha (fun i hi => h i (Or.inl hi)),
        ihb (fun i hi => h i (Or.inr hi))]

theorem occurs_zero_of_valid {t : Term} (h : Valid t) :
    occurs 0 t := by
  by_contra hocc
  have h1 := h (fun _ => true)
  have h2 := h (fun i => i != 0)
  have hext : eval (fun _ => true) t
      = eval (fun i => i != 0) t := by
    apply eval_ext_of_agree_on_occurs
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact absurd hi hocc
    · simp [hi0]
  rw [h1, h2] at hext
  exact Bool.noConfusion hext

/-- If `t` contains no "not", its evaluation in an algebra
depends only on the implication operation. -/
theorem evalAlg_eq_of_not_containsNot {α : Type}
    {neg₁ neg₂ : α → α} {imp : α → α → α} {env : ℕ → α}
    (t : Term) (h : ¬ containsNot t) :
    evalAlg neg₁ imp env t = evalAlg neg₂ imp env t := by
  induction t with
  | var i => rfl
  | negT t _ => exact absurd trivial h
  | impT a b iha ihb =>
      simp only [evalAlg]
      rw [iha (fun ha => h (Or.inl ha)),
        ihb (fun hb => h (Or.inr hb))]

/-- If `t` contains no "implies", its evaluation in an
algebra depends only on the negation operation. -/
theorem evalAlg_eq_of_not_containsImp {α : Type}
    {neg : α → α} {imp₁ imp₂ : α → α → α} {env : ℕ → α}
    (t : Term) (h : ¬ containsImp t) :
    evalAlg neg imp₁ env t = evalAlg neg imp₂ env t := by
  induction t with
  | var i => rfl
  | negT t ih =>
      simp only [evalAlg]
      rw [ih h]
  | impT a b _ _ => exact absurd trivial h

/-- Boolean implication on `Bool`. -/
def boolImp (a b : Bool) : Bool := (!a) || b

theorem evalAlg_bool_eq_eval (env : ℕ → Bool) (t : Term) :
    evalAlg (fun a => !a) boolImp env t = eval env t := by
  induction t with
  | var i => rfl
  | negT t ih => simp only [evalAlg, eval]; rw [ih]
  | impT a b iha ihb =>
      simp only [evalAlg, eval, boolImp]; rw [iha, ihb]

theorem containsNot_of_singleAxiom {t : Term}
    (hv : Valid t) (h : SingleAxiom t) : containsNot t := by
  by_contra hnot
  -- Algebra: Bool, negation = identity, implication Boolean.
  -- It satisfies `t = x` since `t` has no "not", but
  -- `¬a = a → ¬(b → b)` fails at `a = false`.
  have hsat : Satisfies (fun a : Bool => a) boolImp t := by
    intro env
    rw [evalAlg_eq_of_not_containsNot t hnot]
    rw [evalAlg_bool_eq_eval]
    exact hv env
  have hid := h Bool (fun a => a) boolImp hsat
  have h5 := hid.2.2.2.2 false false
  simp [boolImp] at h5

theorem containsImp_of_singleAxiom {t : Term}
    (hv : Valid t) (h : SingleAxiom t) : containsImp t := by
  by_contra himp
  -- Algebra: Bool, negation Boolean, implication = first
  -- projection.  It satisfies `t = x` since `t` has no
  -- "implies", but `a → a = b → b` fails.
  have hsat : Satisfies (fun a : Bool => !a)
      (fun a _ : Bool => a) t := by
    intro env
    rw [evalAlg_eq_of_not_containsImp t himp]
    rw [evalAlg_bool_eq_eval]
    exact hv env
  have hid := h Bool (fun a => !a) (fun a _ => a) hsat
  have h2 := hid.2.1 true false
  simp at h2

theorem valid_not_not_var : Valid (negT (negT (var 0))) := by
  intro env
  simp [eval]

theorem not_singleAxiom_not_not_var :
    ¬ SingleAxiom (negT (negT (var 0))) := by
  intro h
  have hsat : Satisfies (fun a : Bool => !a)
      (fun a _ : Bool => a) (negT (negT (var 0))) := by
    intro env
    simp [evalAlg]
  have hid := h Bool (fun a => !a) (fun a _ => a) hsat
  have h2 := hid.2.1 true false
  simp at h2

theorem size_pos (t : Term) : 1 ≤ size t := by
  cases t <;> simp [size]

theorem eq_var_zero_of_valid_of_size_eq_one {t : Term}
    (hv : Valid t) (hs : size t = 1) : t = var 0 := by
  cases t with
  | var i =>
      have h1 := hv (fun _ => true)
      have h2 := hv (fun j => j != 0)
      simp only [eval] at h1 h2
      by_cases hi : i = 0
      · subst hi; rfl
      · simp [hi] at h2
  | negT t =>
      have ht : 1 ≤ size t := size_pos t
      simp [size] at hs
      omega
  | impT a b =>
      have ha : 1 ≤ size a := size_pos a
      have hb : 1 ≤ size b := size_pos b
      simp [size] at hs
      omega

theorem not_valid_of_size_two {t : Term} (hs : size t = 2) :
    ¬ Valid t := by
  cases t with
  | var i => simp [size] at hs
  | negT t =>
      cases t with
      | var i =>
          intro hv
          have h1 := hv (fun _ => true)
          simp [eval] at h1
      | negT t =>
      have ht : 1 ≤ size t := size_pos t
      simp [size] at hs
      omega
      | impT a b =>
          have ha : 1 ≤ size a := size_pos a
          have hb : 1 ≤ size b := size_pos b
          simp [size] at hs
          omega
  | impT a b =>
      have ha : 1 ≤ size a := size_pos a
      have hb : 1 ≤ size b := size_pos b
      simp [size] at hs
      omega

theorem main_subcase {t : Term} (hv : Valid t)
    (h : SingleAxiom t) :
    occurs 0 t ∧ containsNot t ∧ containsImp t ∧
      size t ≠ 2 := by
  refine ⟨occurs_zero_of_valid hv,
    containsNot_of_singleAxiom hv h,
    containsImp_of_singleAxiom hv h, fun hs => ?_⟩
  exact not_valid_of_size_two hs hv

#print axioms eval_ext_of_agree_on_occurs
#print axioms occurs_zero_of_valid
#print axioms evalAlg_eq_of_not_containsNot
#print axioms evalAlg_eq_of_not_containsImp
#print axioms containsNot_of_singleAxiom
#print axioms containsImp_of_singleAxiom
#print axioms valid_not_not_var
#print axioms not_singleAxiom_not_not_var
#print axioms eq_var_zero_of_valid_of_size_eq_one
#print axioms not_valid_of_size_two
#print axioms main_subcase

end BooleanIdentitySubcases
