import Mathlib.Tactic

/-!
# one-rule-srs-nonlooping — subcases (explicitly non-progress)

Stated problem: for a single string-rewriting rule `l → r`,
a loop is a rewrite sequence `w →+ p w q` (one or more
steps) for some words `w, p, q`.  Is there a single rule
that admits an infinite rewrite sequence but no loop?
(McNaughton conjectured no; RTA problem 95.)  No example
is known among all rules with `|r| ≤ 9`.

This file uses its own explicit definitions below (words
as lists, one-step rewriting by replacing one occurrence
of `l` by `r`).  It is **not** claimed as a proof of the
posed target: the length-increasing case, which is the
whole content, is untouched.

Genuine attempt: bounded search over binary rules with
`|l| ≤ 3`, `|l| < |r| ≤ 5` and `l` not a factor of `r`
(358 rules): breadth-first derivations from `l` and all
seeds of length `≤ 3`, capped at length 22 and depth 20,
found a loop from a short seed for only 6 rules and no
derivation of depth `≥ 8` without a loop; random ternary
rules likewise gave only short derivations.  No candidate
counterexample was found, and no elementary closure of
the length-increasing case was found.

Proved subcases, explicitly non-progress (the elementary
necessary conditions on a counterexample):

* `no_infinite_of_length_lt`: if `|r| < |l|` there is no
  infinite rewrite sequence (lengths strictly decrease);
* `loop_of_infinite_of_length_eq`: if `|r| = |l|` over a
  finite alphabet, every infinite rewrite sequence loops
  (lengths are constant, so some word repeats);
* `loop_of_factor`: if `l` is a factor of `r`, the rule
  loops in one step from `w = l`;
* `necessary_of_counterexample`: hence a non-looping rule
  with an infinite sequence over a finite alphabet must
  satisfy `|l| < |r|` and `l` is not a factor of `r`.
-/

namespace OneRuleSrsSubcases

/-- One rewrite step for the rule `l → r`: replace one
occurrence of `l` by `r`. -/
def Step {α : Type*} (l r w w' : List α) : Prop :=
  ∃ x y : List α, w = x ++ l ++ y ∧ w' = x ++ r ++ y

/-- Zero or more rewrite steps. -/
inductive Reach {α : Type*} (l r : List α) :
    List α → List α → Prop where
  | refl (w : List α) : Reach l r w w
  | step {w u v : List α} :
      Step l r w u → Reach l r u v → Reach l r w v

/-- One or more rewrite steps. -/
def ReachPlus {α : Type*} (l r w w' : List α) : Prop :=
  ∃ u, Step l r w u ∧ Reach l r u w'

/-- The rule `l → r` loops: some word rewrites in one or
more steps to a word containing it as a factor. -/
def Loop {α : Type*} (l r : List α) : Prop :=
  ∃ w p q : List α, ReachPlus l r w (p ++ w ++ q)

/-- An infinite rewrite sequence for the rule `l → r`. -/
def InfiniteSeq {α : Type*} (l r : List α) : Prop :=
  ∃ f : ℕ → List α, ∀ n, Step l r (f n) (f (n + 1))

theorem step_length_add {α : Type*} {l r w w' : List α}
    (h : Step l r w w') :
    w'.length + l.length = w.length + r.length := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  simp [List.length_append]
  omega

theorem reach_of_infinite_le {α : Type*} {l r : List α}
    {f : ℕ → List α} (hf : ∀ n, Step l r (f n) (f (n + 1)))
    {i j : ℕ} (hij : i ≤ j) : Reach l r (f i) (f j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have aux : ∀ k, Reach l r (f i) (f (i + k)) := by
    intro k
    induction k with
    | zero => simpa using Reach.refl (f i)
    | succ k ih =>
      have h1 : Reach l r (f i) (f (i + k)) := ih
      -- append one step at the end, by induction on the reach
      have key : ∀ {a b : List α}, Reach l r a b →
          ∀ {c : List α}, Step l r b c → Reach l r a c := by
        intro a b hab
        induction hab with
        | refl w => intro c hc; exact Reach.step hc (Reach.refl c)
        | step hstep _ ih' =>
            intro c hc; exact Reach.step hstep (ih' hc)
      have hstep : Step l r (f (i + k)) (f (i + k + 1)) := hf (i + k)
      have : i + (k + 1) = i + k + 1 := by omega
      rw [this]
      exact key h1 hstep
  exact aux k

theorem reachPlus_of_infinite_lt {α : Type*} {l r : List α}
    {f : ℕ → List α} (hf : ∀ n, Step l r (f n) (f (n + 1)))
    {i j : ℕ} (hij : i < j) : ReachPlus l r (f i) (f j) := by
  exact ⟨f (i + 1), hf i,
    reach_of_infinite_le hf (by omega : i + 1 ≤ j)⟩

/-- Length-decreasing rules terminate: no infinite
rewrite sequence. -/
theorem no_infinite_of_length_lt {α : Type*} {l r : List α}
    (h : r.length < l.length) : ¬ InfiniteSeq l r := by
  rintro ⟨f, hf⟩
  have key : ∀ n, (f n).length + n ≤ (f 0).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hlen := step_length_add (hf n)
        omega
  have := key ((f 0).length + 1)
  omega

/-- Equal-length rules over a finite alphabet: every
infinite rewrite sequence repeats a word, hence loops. -/
theorem loop_of_infinite_of_length_eq {α : Type*} [Fintype α]
    {l r : List α} (h : r.length = l.length)
    (hinf : InfiniteSeq l r) : Loop l r := by
  obtain ⟨f, hf⟩ := hinf
  have hconst : ∀ n, (f n).length = (f 0).length := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hlen := step_length_add (hf n)
        omega
  -- words of a fixed length over a finite alphabet form a
  -- finite type, so the sequence repeats a value
  haveI : Finite {w : List α // w.length = (f 0).length} :=
    Finite.of_equiv (List.Vector α (f 0).length)
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun w => ⟨w.1, w.2⟩
        left_inv := fun v => by cases v; rfl
        right_inv := fun w => by cases w; rfl }
  let g : ℕ → {w : List α // w.length = (f 0).length} :=
    fun n => ⟨f n, hconst n⟩
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite g
  have hfi : f i = f j := congrArg Subtype.val hEq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨f i, [], [], ?_⟩
    have hplus := reachPlus_of_infinite_lt hf hlt
    simpa [hfi] using hplus
  · refine ⟨f j, [], [], ?_⟩
    have hplus := reachPlus_of_infinite_lt hf hgt
    simpa [← hfi] using hplus

/-- If `l` is a factor of `r`, the rule loops in one step
from `w = l`. -/
theorem loop_of_factor {α : Type*} {l r : List α}
    (h : ∃ p q : List α, r = p ++ l ++ q) : Loop l r := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨l, p, q, ⟨p ++ l ++ q,
    ⟨[], [], by simp, by simp⟩, Reach.refl _⟩⟩

/-- Necessary conditions on a counterexample over a finite
alphabet: length must strictly increase, and `l` must not
be a factor of `r`. -/
theorem necessary_of_counterexample {α : Type*} [Fintype α]
    {l r : List α} (hinf : InfiniteSeq l r) (hnoloop : ¬ Loop l r) :
    l.length < r.length ∧ ¬ ∃ p q : List α, r = p ++ l ++ q := by
  constructor
  · rcases lt_trichotomy r.length l.length with h | h | h
    · exact absurd hinf (no_infinite_of_length_lt h)
    · exact absurd (loop_of_infinite_of_length_eq h hinf) hnoloop
    · exact h
  · intro hfac
    exact hnoloop (loop_of_factor hfac)

/-- Main subcase statement, explicitly non-progress: the
necessary conditions above, packaged. -/
theorem main_subcase {α : Type*} [Fintype α] {l r : List α}
    (hinf : InfiniteSeq l r) (hnoloop : ¬ Loop l r) :
    l.length < r.length ∧ ¬ ∃ p q : List α, r = p ++ l ++ q :=
  necessary_of_counterexample hinf hnoloop

#print axioms no_infinite_of_length_lt
#print axioms loop_of_infinite_of_length_eq
#print axioms loop_of_factor
#print axioms necessary_of_counterexample
#print axioms main_subcase

end OneRuleSrsSubcases
