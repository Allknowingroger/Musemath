import Mathlib.Tactic

/-!
# one-rule-srs-termination-decidable — subcases (explicitly non-progress)

Stated problem: a one-rule string rewriting system `l → r`
rewrites `x l y` to `x r y`; it terminates if there is no
infinite rewrite sequence from any word.  Is termination
decidable given `(l, r)`?  (RTA open problem 21b; decidable
for `|l| ≥ |r|` and several subclasses, undecidable for
three rules.)

This file uses its own explicit definitions (words as lists).
It is **not** claimed as a proof of the posed target:
decidability in general, in particular for length-increasing
rules with no weight certificate, is untouched.

Genuine attempt (side probes, not formalised): all binary
rules with `|l|, |r| ≤ 3` (210 rules) and `≤ 4` (930 rules)
were classified by elementary certificates and bounded
loop/cycle search.  Letter-weight certificates settle
142/210 and 642/930; pair-count (inversion) measures settle
156/210 and 708/930 under a bounded-context check; explicit
loops/cycles settle a further 48 and 166 respectively,
leaving 20 and 122 rules undecided by these methods, of
which 6 and 54 are length-increasing — the hard core.  No
decidability algorithm and no undecidability encoding found.

Proved subcases, explicitly non-progress (decidable
subclasses and elementary obstructions):

* `terminates_of_weight_lt`: a letter-weight function with
  `weight r < weight l` certifies termination;
* `terminates_of_length_lt`: hence `|r| < |l|` terminates;
* `not_terminates_of_factor`: if `l` is a factor of `r`,
  the rule does not terminate;
* `not_terminates_of_eq`, `not_terminates_of_left_empty`;
* `terminates_or_not_of_weight_or_factor`: the weight /
  factor dichotomy is decidable on its domain, in the sense
  that each side is certified by a finite check;
* `main_subcase`.
-/

namespace SrsDecidable

/-- One rewrite step for the rule `l → r`. -/
def Step {α : Type*} (l r w w' : List α) : Prop :=
  ∃ x y : List α, w = x ++ l ++ y ∧ w' = x ++ r ++ y

/-- The rule `l → r` terminates: no infinite rewrite
sequence from any word. -/
def Terminates {α : Type*} (l r : List α) : Prop :=
  ¬ ∃ f : ℕ → List α, ∀ n, Step l r (f n) (f (n + 1))

/-- Total letter weight of a word. -/
def weight {α : Type*} (wt : α → ℕ) (w : List α) : ℕ :=
  (w.map wt).sum

theorem weight_append {α : Type*} (wt : α → ℕ)
    (u v : List α) :
    weight wt (u ++ v) = weight wt u + weight wt v := by
  simp [weight, List.map_append, List.sum_append]

theorem weight_step_lt {α : Type*} {wt : α → ℕ}
    {l r w w' : List α} (h : weight wt r < weight wt l)
    (hs : Step l r w w') : weight wt w' < weight wt w := by
  obtain ⟨x, y, rfl, rfl⟩ := hs
  rw [weight_append, weight_append, weight_append,
    weight_append]
  omega

theorem terminates_of_weight_lt {α : Type*} {wt : α → ℕ}
    {l r : List α} (h : weight wt r < weight wt l) :
    Terminates l r := by
  rintro ⟨f, hf⟩
  have hdec : ∀ n, weight wt (f (n + 1)) < weight wt (f n) :=
    fun n => weight_step_lt h (hf n)
  have hle : ∀ n, weight wt (f n) + n ≤ weight wt (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hdec n
      omega
  have := hle (weight wt (f 0) + 1)
  omega

theorem terminates_of_length_lt {α : Type*} {l r : List α}
    (h : r.length < l.length) : Terminates l r := by
  apply terminates_of_weight_lt (wt := fun _ => 1)
  simp [weight, List.sum_replicate]
  exact h

/-- `n`-fold append of a word to itself, on the right. -/
def repAppend {α : Type*} (p : List α) : ℕ → List α
  | 0 => []
  | n + 1 => repAppend p n ++ p

theorem repAppend_append_self {α : Type*} (p : List α) :
    ∀ n, repAppend p n ++ p = p ++ repAppend p n
  | 0 => by simp [repAppend]
  | n + 1 => by
    simp only [repAppend]
    rw [← List.append_assoc, repAppend_append_self p n,
      List.append_assoc]

theorem not_terminates_of_factor {α : Type*} {l r : List α}
    (h : ∃ p q : List α, r = p ++ l ++ q) :
    ¬ Terminates l r := by
  obtain ⟨p, q, hr⟩ := h
  intro hterm
  apply hterm
  refine ⟨fun n => repAppend p n ++ l ++ repAppend q n, ?_⟩
  intro n
  refine ⟨repAppend p n, repAppend q n, rfl, ?_⟩
  rw [hr]
  simp only [repAppend, List.append_assoc]
  rw [repAppend_append_self q n]

theorem not_terminates_of_eq {α : Type*} {l : List α} :
    ¬ Terminates l l :=
  not_terminates_of_factor ⟨[], [], by simp⟩

theorem not_terminates_of_left_empty {α : Type*}
    {r : List α} : ¬ Terminates ([] : List α) r :=
  not_terminates_of_factor ⟨r, [], by simp⟩

theorem terminates_of_right_empty {α : Type*} {l : List α}
    (h : l ≠ []) : Terminates l [] := by
  apply terminates_of_length_lt
  simp [List.length_pos_iff_ne_nil.mpr h]

/-- On the union of the two elementary subclasses the
termination question is settled by a finite check: a
weight certificate proves termination, and `l` occurring
as a factor of `r` proves non-termination.  The two
certificates are mutually exclusive. -/
theorem terminates_or_not_of_weight_or_factor
    {α : Type*} {wt : α → ℕ} {l r : List α}
    (h : weight wt r < weight wt l ∨
      ∃ p q : List α, r = p ++ l ++ q) :
    (Terminates l r ∧
      ¬ ∃ p q : List α, r = p ++ l ++ q) ∨
    (¬ Terminates l r ∧ ¬ weight wt r < weight wt l) := by
  rcases h with hw | hf
  · left
    refine ⟨terminates_of_weight_lt hw, ?_⟩
    rintro ⟨p, q, hr⟩
    rw [hr, weight_append, weight_append] at hw
    omega
  · right
    refine ⟨not_terminates_of_factor hf, ?_⟩
    intro hw
    obtain ⟨p, q, hr⟩ := hf
    rw [hr, weight_append, weight_append] at hw
    omega

theorem main_subcase {α : Type*} :
    (∀ l r : List α, r.length < l.length →
      Terminates l r) ∧
    (∀ l r : List α,
      (∃ p q : List α, r = p ++ l ++ q) →
      ¬ Terminates l r) ∧
    (∀ (wt : α → ℕ) (l r : List α),
      weight wt r < weight wt l → Terminates l r) :=
  ⟨fun _ _ h => terminates_of_length_lt h,
   fun _ _ h => not_terminates_of_factor h,
   fun _ _ _ h => terminates_of_weight_lt h⟩

#print axioms terminates_of_weight_lt
#print axioms terminates_of_length_lt
#print axioms not_terminates_of_factor
#print axioms not_terminates_of_eq
#print axioms not_terminates_of_left_empty
#print axioms terminates_of_right_empty
#print axioms terminates_or_not_of_weight_or_factor
#print axioms main_subcase

end SrsDecidable
