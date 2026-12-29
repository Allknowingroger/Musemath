import Mathlib.Tactic

/-!
# Word equations in NP — subcases

Own explicit definitions.  Explicitly non-progress: whether
satisfiability of word equations over `{a, b}` is in NP
(equivalently, whether satisfiable equations always have
polynomial-size certificates) is untouched.  We model a side of
an equation as a list of tokens (literal letters or variables),
evaluation under an assignment of words to variables, and prove:
evaluation distributes over concatenation and literal words;
satisfiability is preserved backwards under substitution (in
particular variable renaming); a word commuting with a single
letter is a power of that letter (so `Xa = aX` forces `X = aⁿ`),
and powers of one letter commute; bounded certificates can be
checked by evaluation, bounded satisfiability implies
satisfiability and is monotone in the bound, and evaluation
length is at most the side length times the certificate bound;
and a length obstruction making a sample equation unsatisfiable.
-/

namespace WordEq

/-- A token in a word equation: a literal letter or a variable. -/
inductive Tok where
  | lit (b : Bool)
  | var (n : ℕ)
deriving DecidableEq

/-- One side of a word equation. -/
abbrev Side := List Tok

/-- Evaluate a side under an assignment of words to variables. -/
def eval (σ : ℕ → List Bool) : Side → List Bool
  | [] => []
  | Tok.lit b :: t => b :: eval σ t
  | Tok.var n :: t => σ n ++ eval σ t

/-- An equation is satisfiable if some assignment equalises it. -/
def Satisfiable (l r : Side) : Prop :=
  ∃ σ, eval σ l = eval σ r

/-- Satisfiability with a certificate bound: every variable is
assigned a word of length at most `B`. -/
def BoundedSat (B : ℕ) (l r : Side) : Prop :=
  ∃ σ, (∀ n, (σ n).length ≤ B) ∧ eval σ l = eval σ r

theorem eval_append (σ : ℕ → List Bool) (s t : Side) :
    eval σ (s ++ t) = eval σ s ++ eval σ t := by
  induction s with
  | nil => simp [eval]
  | cons x s ih =>
    cases x with
    | lit b => simp [eval, ih]
    | var n => simp [eval, ih, List.append_assoc]

theorem eval_map_lit (σ : ℕ → List Bool) (w : List Bool) :
    eval σ (w.map Tok.lit) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [eval, ih]

theorem satisfiable_of_eq {l r : Side} (h : l = r) :
    Satisfiable l r :=
  ⟨fun _ => [], by rw [h]⟩

theorem satisfiable_symm {l r : Side} (h : Satisfiable l r) :
    Satisfiable r l := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, hσ.symm⟩

/-- Substitute sides for variables. -/
def subst (τ : ℕ → Side) : Side → Side
  | [] => []
  | Tok.lit b :: t => Tok.lit b :: subst τ t
  | Tok.var n :: t => τ n ++ subst τ t

theorem eval_subst (σ : ℕ → List Bool) (τ : ℕ → Side) (s : Side) :
    eval σ (subst τ s) = eval (fun n => eval σ (τ n)) s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | lit b => simp [subst, eval, ih]
    | var n => simp [subst, eval, ih, eval_append]

/-- Satisfiability of a substituted equation implies
satisfiability of the original equation. -/
theorem satisfiable_of_subst {τ : ℕ → Side} {l r : Side}
    (h : Satisfiable (subst τ l) (subst τ r)) :
    Satisfiable l r := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨fun n => eval σ (τ n), by
    rw [← eval_subst, ← eval_subst]; exact hσ⟩

/-- In particular, satisfiability is preserved backwards under
renaming variables. -/
theorem satisfiable_of_rename {f : ℕ → ℕ} {l r : Side}
    (h : Satisfiable (subst (fun n => [Tok.var (f n)]) l)
      (subst (fun n => [Tok.var (f n)]) r)) :
    Satisfiable l r :=
  satisfiable_of_subst h

/-- A word commuting with a single letter is a power of it:
the solutions of `Xa = aX` are exactly `X = aⁿ`. -/
theorem eq_replicate_of_append_singleton_eq {b : Bool} :
    ∀ w : List Bool, w ++ [b] = [b] ++ w →
      w = List.replicate w.length b := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons c w ih =>
    intro h
    simp only [List.cons_append, List.nil_append] at h
    have hc : c = b := by
      have := congrArg List.head? h
      simpa using this
    obtain rfl : c = b := hc
    have hw : w ++ [c] = [c] ++ w := by
      have h2 := congrArg List.tail h
      simpa using h2
    have hw2 := ih hw
    calc c :: w = c :: List.replicate w.length c := congrArg (fun u => c :: u) hw2
      _ = List.replicate (w.length + 1) c := rfl
      _ = List.replicate (c :: w).length c := by simp

/-- Powers of one letter commute: `aᵐaⁿ = aⁿaᵐ`. -/
theorem replicate_comm (b : Bool) (m n : ℕ) :
    List.replicate m b ++ List.replicate n b =
      List.replicate n b ++ List.replicate m b := by
  rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]

/-- Checking a proposed certificate by evaluation. -/
def check (σ : ℕ → List Bool) (l r : Side) : Bool :=
  eval σ l == eval σ r

theorem check_eq_true_iff (σ : ℕ → List Bool) (l r : Side) :
    check σ l r = true ↔ eval σ l = eval σ r := by
  simp [check]

theorem satisfiable_of_boundedSat {B : ℕ} {l r : Side}
    (h : BoundedSat B l r) : Satisfiable l r := by
  obtain ⟨σ, -, hσ⟩ := h
  exact ⟨σ, hσ⟩

theorem boundedSat_mono {B B' : ℕ} (hB : B ≤ B') {l r : Side}
    (h : BoundedSat B l r) : BoundedSat B' l r := by
  obtain ⟨σ, hlen, hσ⟩ := h
  exact ⟨σ, fun n => le_trans (hlen n) hB, hσ⟩

/-- Evaluation length is bounded by side length times the
certificate bound (checking a bounded certificate produces
output polynomial in the input and the bound). -/
theorem eval_length_le {σ : ℕ → List Bool} {B : ℕ}
    (hB : ∀ n, (σ n).length ≤ B) (s : Side) :
    (eval σ s).length ≤ s.length * max 1 B := by
  induction s with
  | nil => simp [eval]
  | cons x s ih =>
    cases x with
    | lit b =>
      simp only [eval, List.length_cons]
      have h1 : 1 ≤ max 1 B := le_max_left 1 B
      calc (eval σ s).length + 1
          ≤ s.length * max 1 B + max 1 B :=
            Nat.add_le_add ih h1
        _ = (s.length + 1) * max 1 B := by ring
    | var n =>
      simp only [eval, List.length_append, List.length_cons]
      have hn : (σ n).length ≤ max 1 B :=
        le_trans (hB n) (le_max_right 1 B)
      calc (σ n).length + (eval σ s).length
          ≤ max 1 B + s.length * max 1 B :=
            Nat.add_le_add hn ih
        _ = (s.length + 1) * max 1 B := by ring

/-- Length of an evaluation, exactly: literals plus the lengths
of the assigned variable words. -/
theorem eval_length (σ : ℕ → List Bool) (s : Side) :
    (eval σ s).length =
      (s.filter (fun t => match t with
        | Tok.lit _ => true | Tok.var _ => false)).length +
      (s.filterMap (fun t => match t with
        | Tok.lit _ => none | Tok.var n => some (σ n).length)).sum := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | lit b => simp [eval, ih, Nat.add_assoc]; omega
    | var n => simp [eval, ih, Nat.add_left_comm]

/-- A length obstruction: `Xa = aXb` is unsatisfiable. -/
theorem not_satisfiable_length_obstruction :
    ¬ Satisfiable [Tok.var 0, Tok.lit true]
      [Tok.lit true, Tok.var 0, Tok.lit false] := by
  rintro ⟨σ, h⟩
  have hlen := congrArg List.length h
  simp [eval] at hlen

theorem main_subcase :
    (∀ (σ : ℕ → List Bool) (s t : Side),
      eval σ (s ++ t) = eval σ s ++ eval σ t) ∧
    (∀ (w : List Bool) (b : Bool), w ++ [b] = [b] ++ w →
      w = List.replicate w.length b) ∧
    (∀ {B : ℕ} {l r : Side}, BoundedSat B l r → Satisfiable l r) ∧
    ¬ Satisfiable [Tok.var 0, Tok.lit true]
      [Tok.lit true, Tok.var 0, Tok.lit false] :=
  ⟨eval_append,
   fun w _b h => eq_replicate_of_append_singleton_eq w h,
   fun h => satisfiable_of_boundedSat h,
   not_satisfiable_length_obstruction⟩

#print axioms eval_append
#print axioms eval_map_lit
#print axioms satisfiable_of_subst
#print axioms eq_replicate_of_append_singleton_eq
#print axioms replicate_comm
#print axioms check_eq_true_iff
#print axioms boundedSat_mono
#print axioms eval_length_le
#print axioms eval_length
#print axioms not_satisfiable_length_obstruction
#print axioms main_subcase

end WordEq
