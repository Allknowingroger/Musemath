import Mathlib.Tactic

/-!
Non-progress subcases for `ef-lower-bound`, under own explicit
definitions. Superpolynomial lower bounds for Extended Frege
(catalogue known: open; no superpolynomial lower bound even for
Frege) are untouched; no proof-size lower bound is proved here.
-/

namespace EfSubcases

/-- Propositional formulas over variables indexed by naturals. -/
inductive Form where
  | var : ℕ → Form
  | neg : Form → Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | imp : Form → Form → Form
deriving DecidableEq

open Form

/-- Evaluation under a valuation. -/
def eval (v : ℕ → Bool) : Form → Bool
  | var i => v i
  | neg φ => !(eval v φ)
  | conj φ ψ => eval v φ && eval v ψ
  | disj φ ψ => eval v φ || eval v ψ
  | imp φ ψ => !eval v φ || eval v ψ

/-- Formula size: number of nodes. -/
def size : Form → ℕ
  | var _ => 1
  | neg φ => size φ + 1
  | conj φ ψ => size φ + size ψ + 1
  | disj φ ψ => size φ + size ψ + 1
  | imp φ ψ => size φ + size ψ + 1

/-- A tautology holds under every valuation. -/
def Taut (φ : Form) : Prop := ∀ v, eval v φ = true

theorem size_pos (φ : Form) : 0 < size φ := by
  cases φ <;> simp [size]

theorem size_neg (φ : Form) : size (neg φ) = size φ + 1 := rfl

theorem size_conj (φ ψ : Form) :
    size (conj φ ψ) = size φ + size ψ + 1 := rfl

theorem size_imp (φ ψ : Form) :
    size (imp φ ψ) = size φ + size ψ + 1 := rfl

/-- Subformulas are no larger than the whole formula. -/
theorem size_le_conj_left (φ ψ : Form) : size φ ≤ size (conj φ ψ) := by
  simp only [size]; omega

theorem size_le_imp_right (φ ψ : Form) : size ψ ≤ size (imp φ ψ) := by
  simp only [size]; omega

theorem taut_imp_self (φ : Form) : Taut (imp φ φ) := by
  intro v; simp [eval]

theorem taut_em (φ : Form) : Taut (disj φ (neg φ)) := by
  intro v; cases h : eval v φ <;> simp [eval, h]

theorem taut_double_neg (φ : Form) : Taut (imp (neg (neg φ)) φ) := by
  intro v; cases h : eval v φ <;> simp [eval, h]

theorem taut_contrapositive (φ ψ : Form) :
    Taut (imp (imp φ ψ) (imp (neg ψ) (neg φ))) := by
  intro v; cases hφ : eval v φ <;> cases hψ : eval v ψ <;> simp [eval, hφ, hψ]

theorem taut_and_intro (φ ψ : Form) :
    Taut (imp φ (imp ψ (conj φ ψ))) := by
  intro v; cases hφ : eval v φ <;> cases hψ : eval v ψ <;> simp [eval, hφ, hψ]

theorem taut_de_morgan (φ ψ : Form) :
    Taut (imp (neg (conj φ ψ)) (disj (neg φ) (neg ψ))) := by
  intro v; cases hφ : eval v φ <;> cases hψ : eval v ψ <;> simp [eval, hφ, hψ]

/-- Modus ponens is sound. -/
theorem mp_sound {v : ℕ → Bool} {φ ψ : Form}
    (h₁ : eval v (imp φ ψ) = true) (h₂ : eval v φ = true) :
    eval v ψ = true := by
  simp [eval, h₂] at h₁; exact h₁

/-- A toy Frege-style derivability: two axiom schemas and modus
ponens. Extended Frege adds extension variables; only the
substitution shadow of that rule is treated below. -/
inductive Provable : Form → Prop where
  | ax_imp_self (φ : Form) : Provable (imp φ φ)
  | ax_em (φ : Form) : Provable (disj φ (neg φ))
  | mp {φ ψ : Form} : Provable (imp φ ψ) → Provable φ → Provable ψ

/-- Soundness: everything derivable is a tautology. -/
theorem provable_sound {φ : Form} (h : Provable φ) : Taut φ := by
  induction h with
  | ax_imp_self φ => exact taut_imp_self φ
  | ax_em φ => exact taut_em φ
  | mp _ _ ih₁ ih₂ =>
      intro v
      exact mp_sound (ih₁ v) (ih₂ v)

/-- Substituting a formula for a variable (the extension-variable
shadow: a fresh variable defined by a formula). -/
def subst (i : ℕ) (χ : Form) : Form → Form
  | var j => if j = i then χ else var j
  | neg φ => neg (subst i χ φ)
  | conj φ ψ => conj (subst i χ φ) (subst i χ ψ)
  | disj φ ψ => disj (subst i χ φ) (subst i χ ψ)
  | imp φ ψ => imp (subst i χ φ) (subst i χ ψ)

theorem eval_subst (v : ℕ → Bool) (i : ℕ) (χ φ : Form) :
    eval v (subst i χ φ) =
      eval (Function.update v i (eval v χ)) φ := by
  induction φ with
  | var j =>
      by_cases h : j = i <;> simp [subst, eval, h, Function.update]
  | neg φ ih => simp [subst, eval, ih]
  | conj φ ψ ihφ ihψ => simp [subst, eval, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [subst, eval, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [subst, eval, ihφ, ihψ]

/-- Substitution preserves tautologies. -/
theorem taut_subst {φ : Form} (h : Taut φ) (i : ℕ) (χ : Form) :
    Taut (subst i χ φ) := by
  intro v; rw [eval_subst]; exact h _

/-- Substitution can blow up size: each occurrence of the variable
is replaced by a copy of `χ`. The bound is by size times size. -/
theorem size_subst_le (i : ℕ) (χ φ : Form) :
    size (subst i χ φ) ≤ size φ * size χ + size φ := by
  induction φ with
  | var j =>
      by_cases h : j = i <;> simp [subst, size, h]
  | neg φ ih =>
      simp only [subst, size]
      have := size_pos χ
      nlinarith [ih]
  | conj φ ψ ihφ ihψ =>
      simp only [subst, size]
      nlinarith [ihφ, ihψ, size_pos χ, size_pos φ, size_pos ψ]
  | disj φ ψ ihφ ihψ =>
      simp only [subst, size]
      nlinarith [ihφ, ihψ, size_pos χ, size_pos φ, size_pos ψ]
  | imp φ ψ ihφ ihψ =>
      simp only [subst, size]
      nlinarith [ihφ, ihψ, size_pos χ, size_pos φ, size_pos ψ]

/-- Clauses as finite sets of literals `(polarity, variable)`. -/
def litEval (v : ℕ → Bool) (l : Bool × ℕ) : Bool :=
  if l.1 then v l.2 else !(v l.2)

def clauseEval (v : ℕ → Bool) (C : Finset (Bool × ℕ)) : Prop :=
  ∃ l ∈ C, litEval v l = true

/-- Resolution is sound: a resolvent of two satisfied clauses is
satisfied. -/
theorem resolvent_sound {v : ℕ → Bool} {C D : Finset (Bool × ℕ)}
    {i : ℕ}
    (hC : clauseEval v (insert (true, i) C))
    (hD : clauseEval v (insert (false, i) D)) :
    clauseEval v (C ∪ D) := by
  obtain ⟨l, hl, hle⟩ := hC
  obtain ⟨m, hm, hme⟩ := hD
  by_cases hvi : v i = true
  · -- then the second clause is satisfied inside D
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · simp [litEval, hvi] at hme
    · exact ⟨m, Finset.mem_union_right C hm, hme⟩
  · have hvi' : v i = false := by cases h : v i <;> simp_all
    rw [Finset.mem_insert] at hl
    rcases hl with rfl | hl
    · simp [litEval, hvi'] at hle
    · exact ⟨l, Finset.mem_union_left D hl, hle⟩

/-- Pigeonhole shadow: there is no injection from `n + 1` pigeons
into `n` holes, so the pigeonhole formulas are unsatisfiable. -/
theorem no_inj_succ (n : ℕ) (f : Fin (n + 1) → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have h := Fintype.card_le_of_injective f hf
  simp at h

/-- Counting shadow: `n` variables have `2 ^ n` valuations. -/
theorem card_valuations (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Scale arithmetic: exponentials eventually beat any fixed
polynomial power, the gap a superpolynomial lower bound would
have to exhibit for proof size. -/
theorem scale_window (n : ℕ) :
    n < 2 ^ n ∧ 20 ^ 3 < 2 ^ 20 ∧ 100 ^ 2 < 2 ^ 100 := by
  refine ⟨Nat.lt_two_pow_self, by norm_num, by norm_num⟩

theorem main_subcase : Taut (imp (var 0) (var 0)) ∧
    (∀ n : ℕ, ¬ ∃ f : Fin (n + 1) → Fin n, Function.Injective f) := by
  refine ⟨taut_imp_self _, fun n ⟨f, hf⟩ => no_inj_succ n f hf⟩

#print axioms size_pos
#print axioms taut_em
#print axioms taut_contrapositive
#print axioms mp_sound
#print axioms provable_sound
#print axioms eval_subst
#print axioms taut_subst
#print axioms size_subst_le
#print axioms resolvent_sound
#print axioms no_inj_succ
#print axioms card_valuations
#print axioms scale_window
#print axioms main_subcase

end EfSubcases
