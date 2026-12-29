import Mathlib.Tactic

/-!
# single-axiom-implication-negation-21 — subcases (explicitly non-progress)

Stated problem: write `C x y` for "x implies y" and `N x` for
"not x".  Take the single axiom `CCCpNqrCCCCsNstCrqCsq` together
with substitution and modus ponens.  Can every tautology built
from `C` and `N` be derived?  Meredith found an axiom of this
length (21 symbols) in 1953; whether this other formula works is
open.  This file uses its own explicit definitions and is **not**
claimed as a proof of the posed target; completeness is untouched.

Genuine attempt (double thinking time): condensed-detachment
breadth-first search (unify the antecedent of a derived implication
with a derived formula, cap on formula size 80) derived 305
formulas in 6 rounds (size cap 80) and 7,928 in 7 rounds (cap 100); the standard weakening
tautology `CpCqp` appeared at round 6, but `Cpp`, Clavius,
contraposition, double-negation and syllogism/distribution targets
did not appear in rounds up to 7 (round 8 timed out incomplete and
is not used).  Countermodel search: exhaustive over all 128
two-valued implication/negation/designated-set algebras found no
countermodel refuting `Cpp`; hill-climbing over three-valued
algebras (60 restarts) reached 6 axiom violations with one `Cpp`
failure, no countermodel.  No completeness proof and no refutation
was found.

Proved here, explicitly non-progress for the posed target: the
axiom is a tautology; derivability (axiom + substitution + modus
ponens) is sound for Boolean evaluation; and `CpCqp` is derivable,
by an explicit condensed-detachment derivation found by the search
above and replayed step by step.
-/

namespace SingleAxiom

/-- Formulas in implication and negation over variables `ℕ`. -/
inductive Formula where
  | var : ℕ → Formula
  | not : Formula → Formula
  | imp : Formula → Formula → Formula
deriving DecidableEq, Repr

/-- Substitution of formulas for variables. -/
def subst (σ : ℕ → Formula) : Formula → Formula
  | .var n => σ n
  | .not f => .not (subst σ f)
  | .imp f g => .imp (subst σ f) (subst σ g)

/-- Boolean evaluation. -/
def eval (env : ℕ → Bool) : Formula → Bool
  | .var n => env n
  | .not f => !(eval env f)
  | .imp f g => (!eval env f) || eval env g

/-- The candidate axiom `CCCpNqrCCCCsNstCrqCsq`, with
`p q r s t` as variables `0 1 2 3 4`. -/
def axiomFormula : Formula :=
  .imp (.imp (.imp (.var 0) (.not (.var 1))) (.var 2))
    (.imp (.imp (.imp (.imp (.var 3) (.not (.var 3))) (.var 4))
      (.imp (.var 2) (.var 1))) (.imp (.var 3) (.var 1)))

/-- Derivability from the axiom by substitution and modus ponens. -/
inductive Derivable : Formula → Prop where
  | ax : Derivable axiomFormula
  | subst {f : Formula} : Derivable f → (σ : ℕ → Formula) →
      Derivable (subst σ f)
  | mp {a b : Formula} : Derivable (.imp a b) → Derivable a →
      Derivable b

/-- Evaluation commutes with substitution. -/
theorem eval_subst (env : ℕ → Bool) (σ : ℕ → Formula) (f : Formula) :
    eval env (subst σ f) = eval (fun n => eval env (σ n)) f := by
  induction f with
  | var n => rfl
  | not f ih => simp [subst, eval, ih]
  | imp f g ihf ihg => simp [subst, eval, ihf, ihg]

/-- The candidate axiom is a tautology. -/
theorem axiom_tautology (env : ℕ → Bool) :
    eval env axiomFormula = true := by
  cases h0 : env 0 <;> cases h1 : env 1 <;> cases h2 : env 2 <;>
    cases h3 : env 3 <;> cases h4 : env 4 <;>
    simp [axiomFormula, eval, h0, h1, h2, h3, h4]

/-- Soundness: every derivable formula is a tautology. -/
theorem sound {f : Formula} (h : Derivable f) (env : ℕ → Bool) :
    eval env f = true := by
  induction h generalizing env with
  | ax => exact axiom_tautology env
  | subst _ σ ih =>
      rw [eval_subst]
      exact ih _
  | mp _ _ ih1 ih2 =>
      have h1 := ih1 env
      have h2 := ih2 env
      simp only [eval, h2, Bool.not_true, Bool.false_or] at h1
      exact h1

/-- The weakening tautology `CpCqp` is derivable, by the explicit
condensed-detachment derivation found by search (each step is a
substitution instance of an earlier formula, then modus ponens). -/
theorem derivable_weakening :
    Derivable (.imp (.var 0) (.imp (.var 1) (.var 0))) := by
  have h0 : Derivable (Formula.imp (Formula.imp (Formula.imp (Formula.var 0) (Formula.not (Formula.var 1))) (Formula.var 2)) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 3) (Formula.not (Formula.var 3))) (Formula.var 4)) (Formula.imp (Formula.var 2) (Formula.var 1))) (Formula.imp (Formula.var 3) (Formula.var 1)))) := Derivable.ax
  have h1 : Derivable (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 3) (Formula.not (Formula.var 3))) (Formula.var 4)) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 1)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))) (Formula.var 1))) (Formula.imp (Formula.var 3) (Formula.var 1))) := by
    have hmaj := Derivable.subst h0 (fun n => match n with
      | 0 => (Formula.imp (Formula.var 5) (Formula.not (Formula.var 6)))
      | 1 => (Formula.var 1)
      | 2 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 1)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6)))
      | 3 => (Formula.var 3)
      | 4 => (Formula.var 4)
      | _ => Formula.var n)
    have hmin := Derivable.subst h0 (fun n => match n with
      | 0 => (Formula.var 5)
      | 1 => (Formula.var 6)
      | 2 => (Formula.not (Formula.var 1))
      | 3 => (Formula.var 8)
      | 4 => (Formula.var 9)
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h2 : Derivable (Formula.imp (Formula.var 11) (Formula.imp (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))) (Formula.var 11))) := by
    have hmaj := Derivable.subst h1 (fun n => match n with
      | 1 => (Formula.imp (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))) (Formula.var 11))
      | 3 => (Formula.var 11)
      | 4 => (Formula.var 12)
      | 6 => (Formula.var 11)
      | 8 => (Formula.var 12)
      | 9 => (Formula.not (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))))
      | _ => Formula.var n)
    have hmin := Derivable.subst h0 (fun n => match n with
      | 0 => (Formula.var 11)
      | 1 => (Formula.var 11)
      | 2 => (Formula.var 12)
      | 3 => (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12)))
      | 4 => (Formula.imp (Formula.not (Formula.imp (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))) (Formula.var 11))) (Formula.var 11))
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h3 : Derivable (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))))) (Formula.var 11)) := by
    have hmaj := Derivable.subst h1 (fun n => match n with
      | 1 => (Formula.var 11)
      | 3 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6)))))
      | 4 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 18) (Formula.not (Formula.var 18))) (Formula.var 19)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 16))) (Formula.imp (Formula.var 18) (Formula.var 16))) (Formula.var 11))
      | 6 => (Formula.var 6)
      | 8 => (Formula.var 8)
      | 9 => (Formula.var 9)
      | _ => Formula.var n)
    have hmin := Derivable.subst h1 (fun n => match n with
      | 1 => (Formula.var 11)
      | 3 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6)))
      | 4 => (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 8) (Formula.not (Formula.var 8))) (Formula.var 9)) (Formula.imp (Formula.not (Formula.var 11)) (Formula.var 6))) (Formula.imp (Formula.var 8) (Formula.var 6))))))
      | 6 => (Formula.var 16)
      | 8 => (Formula.var 18)
      | 9 => (Formula.var 19)
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h4 : Derivable (Formula.imp (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 21) (Formula.not (Formula.var 21))) (Formula.var 22)) (Formula.imp (Formula.not (Formula.var 24)) (Formula.var 19))) (Formula.imp (Formula.var 21) (Formula.var 19))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 21) (Formula.not (Formula.var 21))) (Formula.var 22)) (Formula.imp (Formula.not (Formula.var 24)) (Formula.var 19))) (Formula.imp (Formula.var 21) (Formula.var 19))))) (Formula.var 24))) := by
    have hmaj := Derivable.subst h2 (fun n => match n with
      | 11 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 21) (Formula.not (Formula.var 21))) (Formula.var 22)) (Formula.imp (Formula.not (Formula.var 24)) (Formula.var 19))) (Formula.imp (Formula.var 21) (Formula.var 19))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 21) (Formula.not (Formula.var 21))) (Formula.var 22)) (Formula.imp (Formula.not (Formula.var 24)) (Formula.var 19))) (Formula.imp (Formula.var 21) (Formula.var 19))))) (Formula.var 24))
      | 12 => (Formula.var 12)
      | _ => Formula.var n)
    have hmin := Derivable.subst h3 (fun n => match n with
      | 6 => (Formula.var 19)
      | 8 => (Formula.var 21)
      | 9 => (Formula.var 22)
      | 11 => (Formula.var 24)
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h5 : Derivable (Formula.imp (Formula.imp (Formula.var 12) (Formula.not (Formula.var 12))) (Formula.imp (Formula.imp (Formula.var 25) (Formula.not (Formula.var 25))) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 34) (Formula.not (Formula.var 34))) (Formula.var 35)) (Formula.imp (Formula.not (Formula.var 37)) (Formula.var 32))) (Formula.imp (Formula.var 34) (Formula.var 32))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 34) (Formula.not (Formula.var 34))) (Formula.var 35)) (Formula.imp (Formula.not (Formula.var 37)) (Formula.var 32))) (Formula.imp (Formula.var 34) (Formula.var 32))))) (Formula.var 37)))) := by
    have hmaj := Derivable.subst h2 (fun n => match n with
      | 11 => (Formula.imp (Formula.imp (Formula.var 25) (Formula.not (Formula.var 25))) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 34) (Formula.not (Formula.var 34))) (Formula.var 35)) (Formula.imp (Formula.not (Formula.var 37)) (Formula.var 32))) (Formula.imp (Formula.var 34) (Formula.var 32))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 34) (Formula.not (Formula.var 34))) (Formula.var 35)) (Formula.imp (Formula.not (Formula.var 37)) (Formula.var 32))) (Formula.imp (Formula.var 34) (Formula.var 32))))) (Formula.var 37)))
      | 12 => (Formula.var 12)
      | _ => Formula.var n)
    have hmin := Derivable.subst h4 (fun n => match n with
      | 12 => (Formula.var 25)
      | 19 => (Formula.var 32)
      | 21 => (Formula.var 34)
      | 22 => (Formula.var 35)
      | 24 => (Formula.var 37)
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h6 : Derivable (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 3) (Formula.not (Formula.var 3))) (Formula.var 4)) (Formula.imp (Formula.imp (Formula.imp (Formula.var 30) (Formula.not (Formula.var 30))) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 42)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 42)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))))) (Formula.var 42))) (Formula.var 17))) (Formula.imp (Formula.var 3) (Formula.var 17))) := by
    have hmaj := Derivable.subst h0 (fun n => match n with
      | 0 => (Formula.var 17)
      | 1 => (Formula.var 17)
      | 2 => (Formula.imp (Formula.imp (Formula.var 30) (Formula.not (Formula.var 30))) (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 42)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 42)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))))) (Formula.var 42)))
      | 3 => (Formula.var 3)
      | 4 => (Formula.var 4)
      | _ => Formula.var n)
    have hmin := Derivable.subst h5 (fun n => match n with
      | 12 => (Formula.var 17)
      | 25 => (Formula.var 30)
      | 32 => (Formula.var 37)
      | 34 => (Formula.var 39)
      | 35 => (Formula.var 40)
      | 37 => (Formula.var 42)
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have h7 : Derivable (Formula.imp (Formula.var 44) (Formula.imp (Formula.var 46) (Formula.var 44))) := by
    have hmaj := Derivable.subst h6 (fun n => match n with
      | 3 => (Formula.var 44)
      | 4 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 44)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 44)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37)))))
      | 17 => (Formula.imp (Formula.var 46) (Formula.var 44))
      | 30 => (Formula.imp (Formula.var 46) (Formula.not (Formula.var 46)))
      | 37 => (Formula.var 37)
      | 39 => (Formula.var 39)
      | 40 => (Formula.var 40)
      | 42 => (Formula.var 44)
      | _ => Formula.var n)
    have hmin := Derivable.subst h0 (fun n => match n with
      | 0 => (Formula.var 44)
      | 1 => (Formula.var 44)
      | 2 => (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 44)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37))) (Formula.not (Formula.imp (Formula.imp (Formula.imp (Formula.imp (Formula.var 39) (Formula.not (Formula.var 39))) (Formula.var 40)) (Formula.imp (Formula.not (Formula.var 44)) (Formula.var 37))) (Formula.imp (Formula.var 39) (Formula.var 37)))))
      | 3 => (Formula.var 46)
      | 4 => (Formula.not (Formula.imp (Formula.var 46) (Formula.not (Formula.var 46))))
      | _ => Formula.var n)
    exact Derivable.mp hmaj hmin
  have hfin := Derivable.subst h7 (fun n => match n with
      | 44 => (Formula.var 0)
      | 46 => (Formula.var 1)
      | _ => Formula.var n)
  exact hfin

/-- Combined subcase: the axiom is a tautology, derivability is
sound, and weakening `CpCqp` is derivable. -/
theorem main_subcase :
    (∀ env : ℕ → Bool, eval env axiomFormula = true)
      ∧ (∀ {f : Formula}, Derivable f →
          ∀ env : ℕ → Bool, eval env f = true)
      ∧ Derivable (.imp (.var 0) (.imp (.var 1) (.var 0))) :=
  ⟨axiom_tautology, fun h => sound h, derivable_weakening⟩

end SingleAxiom

#print axioms SingleAxiom.eval_subst
#print axioms SingleAxiom.axiom_tautology
#print axioms SingleAxiom.sound
#print axioms SingleAxiom.derivable_weakening
#print axioms SingleAxiom.main_subcase
