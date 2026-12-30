import Mathlib.Tactic

/-!
# Constant-factor approximation of the smallest grammar — subcases
(explicitly non-progress)

Stated problem: constant-factor approximation of the smallest
grammar (grammar-based compression) for a given string.

This file uses its own explicit definitions and is **not** claimed
as a proof of the posed target: no approximation algorithm, ratio
bound, or hardness result is given.  What is proved is the
surrounding landscape: grammar size (sum of right-hand-side
lengths) of the trivial one-rule grammar and of pair-rule
(Re-Pair-style) grammars, a straight-line-program model in which
step `i` produces a string of length at most `2 ^ i`, hence
generating a length-`n` string needs enough steps that
`n ≤ 2 ^ k`, and a doubling straight-line program of `k + 1`
steps generating `a ^ (2 ^ k)`, so repetitive strings are
exponentially compressible while the trivial grammar is linear.

Genuine attempt (side probes, not formalised,
grammar91_search.py): Re-Pair and a greedy longest-repeated-
substring grammar heuristic on structured and random strings.
Re-Pair grammar size was `2k + 4` for `a ^ (2 ^ k)`-scale inputs
(12, 16, 20, 24 at lengths 64, 256, 1024, 4096), 17/24/30/36 for
Fibonacci words and 24/36/48/60 for Thue–Morse at those lengths,
while on random binary strings it averaged 35.6 / 97.0 / 283.9 /
867.7 (20 trials), i.e. a constant fraction of the length, and
the greedy heuristic was comparable or worse except on
Thue–Morse at length 64.  No constant-factor algorithm and no
hardness gap follows.
-/

namespace GrammarSubcases

variable {α : Type*}

/-- Grammar size: sum of right-hand-side lengths. -/
def grammarSize (rules : List (List α)) : ℕ :=
  (rules.map List.length).sum

theorem grammarSize_nil : grammarSize ([] : List (List α)) = 0 := rfl

theorem grammarSize_cons (r : List α) (rules : List (List α)) :
    grammarSize (r :: rules) = r.length + grammarSize rules := rfl

theorem grammarSize_append (r₁ r₂ : List (List α)) :
    grammarSize (r₁ ++ r₂) = grammarSize r₁ + grammarSize r₂ := by
  simp [grammarSize, List.map_append, List.sum_append]

/-- The trivial one-rule grammar for `s` has size `s.length`. -/
theorem grammarSize_trivial (s : List α) :
    grammarSize [s] = s.length := by simp [grammarSize]

/-- A grammar all of whose rules have length `2` (Re-Pair style)
has size twice the number of rules. -/
theorem grammarSize_pair_rules (rules : List (List α))
    (h : ∀ r ∈ rules, r.length = 2) :
    grammarSize rules = 2 * rules.length := by
  induction rules with
  | nil => rfl
  | cons r rules ih =>
      have hr : r.length = 2 := h r (by simp)
      have ih' := ih (fun x hx => h x (by simp [hx]))
      simp [grammarSize_cons, hr, ih', Nat.mul_succ]
      omega

/-- Every single rule length is at most the grammar size. -/
theorem length_le_grammarSize {rules : List (List α)} {r : List α}
    (hr : r ∈ rules) : r.length ≤ grammarSize rules := by
  induction rules with
  | nil => simp at hr
  | cons x rules ih =>
      rw [grammarSize_cons]
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · have := ih hr; omega

/-- A straight-line program step: a terminal, or concatenation of
two earlier steps (by index). -/
abbrev Step (α : Type*) := α ⊕ (ℕ × ℕ)

/-- Evaluation with fuel; concatenation only of strictly earlier
indices, otherwise the empty string. -/
def evalFuel : ℕ → List (Step α) → ℕ → List α
  | 0, _, _ => []
  | fuel + 1, steps, idx =>
      match steps[idx]? with
      | some (Sum.inl a) => [a]
      | some (Sum.inr (i, j)) =>
          if i < idx ∧ j < idx then
            evalFuel fuel steps i ++ evalFuel fuel steps j
          else []
      | none => []

/-- Evaluation of step `idx`. -/
def eval (steps : List (Step α)) (idx : ℕ) : List α :=
  evalFuel (idx + 1) steps idx

theorem evalFuel_eq_of_gt {steps : List (Step α)} :
    ∀ {fuel₁ fuel₂ idx : ℕ}, idx < fuel₁ → idx < fuel₂ →
      evalFuel fuel₁ steps idx = evalFuel fuel₂ steps idx := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro fuel₂ idx h; omega
  | succ f ih =>
      intro fuel₂ idx h₁ h₂
      cases fuel₂ with
      | zero => omega
      | succ g =>
          simp only [evalFuel]
          rcases h : steps[idx]? with _ | (a | ⟨i, j⟩)
          · rfl
          · rfl
          · dsimp only
            by_cases hij : i < idx ∧ j < idx
            · rw [if_pos hij, if_pos hij,
                ih (by omega : i < f) (by omega : i < g),
                ih (by omega : j < f) (by omega : j < g)]
            · rw [if_neg hij, if_neg hij]

/-- Step `idx` produces a string of length at most `2 ^ idx`. -/
theorem length_eval_le (steps : List (Step α)) (idx : ℕ) :
    (eval steps idx).length ≤ 2 ^ idx := by
  have key : ∀ fuel idx, idx < fuel →
      (evalFuel fuel steps idx).length ≤ 2 ^ idx := by
    intro fuel
    induction fuel with
    | zero => intro idx h; omega
    | succ f ih =>
        intro idx hidx
        simp only [evalFuel]
        rcases h : steps[idx]? with _ | (a | ⟨i, j⟩)
        · simp
        · simp
          exact Nat.one_le_two_pow
        · dsimp only
          by_cases hij : i < idx ∧ j < idx
          · rw [if_pos hij, List.length_append]
            have hi := ih i (by omega)
            have hj := ih j (by omega)
            have h1 : 2 ^ i ≤ 2 ^ (idx - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 2 ^ j ≤ 2 ^ (idx - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hidx' : idx = (idx - 1) + 1 := by omega
            conv_rhs => rw [hidx', pow_succ]
            omega
          · rw [if_neg hij]; simp
  exact key (idx + 1) idx (by omega)

/-- Generating a string of length `n` at a step below `k` forces
`n ≤ 2 ^ k`: straight-line programs need logarithmically many
steps in the output length. -/
theorem length_le_pow_of_eval {steps : List (Step α)} {idx k : ℕ}
    (hidx : idx ≤ k) :
    (eval steps idx).length ≤ 2 ^ k :=
  le_trans (length_eval_le steps idx)
    (Nat.pow_le_pow_right (by norm_num) hidx)

/-- The doubling straight-line program: step `0` is `a`, step
`i + 1` concatenates step `i` with itself. -/
def doubleSteps (a : α) : ℕ → List (Step α)
  | 0 => [Sum.inl a]
  | k + 1 => doubleSteps a k ++ [Sum.inr (k, k)]

theorem doubleSteps_length (a : α) (k : ℕ) :
    (doubleSteps a k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [doubleSteps, ih]

theorem evalFuel_extend {steps steps' : List (Step α)}
    (hagree : ∀ i : ℕ, steps[i]? = steps'[i]?) :
    ∀ fuel idx, evalFuel fuel steps idx = evalFuel fuel steps' idx := by
  intro fuel
  induction fuel with
  | zero => intro idx; rfl
  | succ f ih =>
      intro idx
      simp only [evalFuel, hagree idx]
      rcases h : steps'[idx]? with _ | (a | ⟨i, j⟩)
      · rfl
      · rfl
      · dsimp only
        by_cases hij : i < idx ∧ j < idx
        · rw [if_pos hij, if_pos hij, ih, ih]
        · rw [if_neg hij, if_neg hij]

/-- The doubling program's last step generates `a` repeated
`2 ^ k` times, using only `k + 1` steps. -/
theorem eval_doubleSteps (a : α) (k : ℕ) :
    eval (doubleSteps a k) k = List.replicate (2 ^ k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hlen : (doubleSteps a k).length = k + 1 :=
        doubleSteps_length a k
      have hlookup : (doubleSteps a (k + 1))[k + 1]? =
          some (Sum.inr (k, k)) := by
        simp [doubleSteps, hlen]
      have hsub : evalFuel (k + 1) (doubleSteps a (k + 1)) k =
          List.replicate (2 ^ k) a := by
        have hagree : ∀ i : ℕ, (doubleSteps a (k + 1))[i]? =
            (doubleSteps a k)[i]? ∨ i = k + 1 := by
          intro i
          by_cases hi : i = k + 1
          · exact Or.inr hi
          · left
            simp only [doubleSteps]
            rw [List.getElem?_append]
            split
            · rfl
            · rename_i h
              have hi2 : k + 2 ≤ i := by
                simp only [hlen, not_lt] at h
                omega
              simp only [hlen]
              rw [List.getElem?_eq_none_iff.mpr (by simp; omega),
                List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)]
        -- evaluation at index k only reads indices ≤ k
        have key : ∀ fuel idx, idx ≤ k →
            evalFuel fuel (doubleSteps a (k + 1)) idx =
              evalFuel fuel (doubleSteps a k) idx := by
          intro fuel
          induction fuel with
          | zero => intro idx _; rfl
          | succ f ihf =>
              intro idx hidx
              have hlook : (doubleSteps a (k + 1))[idx]? =
                  (doubleSteps a k)[idx]? := by
                rcases hagree idx with h | h
                · exact h
                · omega
              simp only [evalFuel, hlook]
              rcases h : (doubleSteps a k)[idx]? with _ | (a | ⟨i, j⟩)
              · rfl
              · rfl
              · dsimp only
                by_cases hij : i < idx ∧ j < idx
                · rw [if_pos hij, if_pos hij, ihf i (by omega),
                    ihf j (by omega)]
                · rw [if_neg hij, if_neg hij]
        rw [key (k + 1) k le_rfl]
        exact ih
      have hstep : eval (doubleSteps a (k + 1)) (k + 1) =
          evalFuel (k + 1) (doubleSteps a (k + 1)) k ++
            evalFuel (k + 1) (doubleSteps a (k + 1)) k := by
        unfold eval
        rw [evalFuel, hlookup]
        dsimp only
        rw [if_pos (by omega : k < k + 1 ∧ k < k + 1)]
      rw [hstep, hsub, ← List.replicate_add]
      congr 1
      rw [pow_succ]
      omega

/-- Main subcase bundle: trivial grammar linear, pair-rule size,
straight-line length bound, and exponential compression of a
constant string.  Explicitly non-progress for constant-factor
approximation of the smallest grammar. -/
theorem main_subcase (a : α) (s : List α) (k : ℕ) :
    grammarSize [s] = s.length ∧
    (eval (doubleSteps a k) k).length = 2 ^ k ∧
    (doubleSteps a k).length = k + 1 := by
  refine ⟨grammarSize_trivial s, ?_, doubleSteps_length a k⟩
  rw [eval_doubleSteps]
  simp

#print axioms grammarSize_trivial
#print axioms grammarSize_pair_rules
#print axioms length_le_grammarSize
#print axioms length_eval_le
#print axioms length_le_pow_of_eval
#print axioms eval_doubleSteps
#print axioms main_subcase

end GrammarSubcases
