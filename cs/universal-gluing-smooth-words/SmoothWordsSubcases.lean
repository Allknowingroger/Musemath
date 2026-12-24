import Mathlib.Tactic

/-!
# universal-gluing-smooth-words — subcases (explicitly non-progress)

Stated problem: a finite word on letters `1, 2` with no three
equal letters in a row has derivative the word of its run
lengths, omitting a first or last run of length one.  A word is
smooth if it and all its derivatives have no three equal letters
in a row.  Given two smooth words `u, v`, is there always `w`
with `u ++ w ++ v` smooth?

The upstream definitions were not in the extracted statement, so
this file uses its own explicit definitions below and is **not**
claimed as a proof of the posed target.  The universal gluing
question itself is untouched.

Genuine attempt: exact enumeration of smooth words (counts by
length `1..15`: `2,4,6,10,14,18,26,34,42,50,62,78,94,110,126`)
and exact gluing search for all `114^2 = 12996` pairs of smooth
words of length at most `8`: `314` pairs admit no joining word
of length at most `8`.  For example `u = 11211`,
`v = 1121121` first join at middle length `10`
(`w = 2212112122`, formalised below), so no short universal
joining bound exists.  That computation is a side probe, not
formalised, except for the explicit example.

Proved subcases, explicitly non-progress:
* the derivative of a smooth word is smooth;
* smoothness is equivalent to the word and its derivative
  satisfying the one-step condition recursively in the sense
  below (`smooth_of_deriv`);
* empty-side gluing: `[]` joins `[]` to any smooth word and
  any smooth word to `[]`;
* the explicit hard pair above is joined by the length-10 word.
-/

namespace SmoothWords

/-- Auxiliary for `runs`: current letter and its count so far. -/
def runsAux : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | a, c, [] => [(a, c)]
  | a, c, x :: t =>
      if x = a then runsAux a (c + 1) t else (a, c) :: runsAux x 1 t

/-- Runs of a word, as `(letter, run length)` pairs. -/
def runs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: t => runsAux x 1 t

/-- Trim a leading and a trailing `1` from a list of run lengths. -/
def trim (l : List ℕ) : List ℕ :=
  let l₁ := match l with
    | 1 :: t => t
    | _ => l
  match l₁.reverse with
  | 1 :: t => t.reverse
  | _ => l₁

/-- Derivative: run lengths, omitting first/last singleton runs. -/
def deriv (w : List ℕ) : List ℕ :=
  trim ((runs w).map Prod.snd)

/-- One-step condition: letters are `1` or `2`, no run exceeds `2`. -/
def NoTriple (w : List ℕ) : Prop :=
  (∀ x ∈ w, x = 1 ∨ x = 2) ∧ ∀ p ∈ runs w, p.2 ≤ 2

instance (w : List ℕ) : Decidable (NoTriple w) := by
  unfold NoTriple
  infer_instance

/-- Smooth: every iterate of the derivative satisfies `NoTriple`. -/
def Smooth (w : List ℕ) : Prop :=
  ∀ k : ℕ, NoTriple (deriv^[k] w)

theorem deriv_nil : deriv [] = [] := by decide

theorem smooth_empty : Smooth [] := by
  intro k
  induction k with
  | zero => exact ⟨by simp, by simp [runs]⟩
  | succ k ih =>
    have : deriv^[k + 1] ([] : List ℕ) = [] := by
      rw [Function.iterate_succ_apply, deriv_nil]
      exact Function.iterate_fixed deriv_nil k
    rw [this]
    exact ⟨by simp, by simp [runs]⟩

theorem smooth_deriv {w : List ℕ} (h : Smooth w) : Smooth (deriv w) := by
  intro k
  have := h (k + 1)
  rwa [Function.iterate_succ_apply] at this

theorem smooth_of_deriv {w : List ℕ} (h₀ : NoTriple w)
    (h₁ : Smooth (deriv w)) : Smooth w := by
  intro k
  cases k with
  | zero => simpa using h₀
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact h₁ k

theorem noTriple_of_smooth {w : List ℕ} (h : Smooth w) : NoTriple w := by
  simpa using h 0

/-- Empty-side gluing on the left. -/
theorem glue_empty_left {v : List ℕ} (hv : Smooth v) :
    ∃ w : List ℕ, Smooth ([] ++ w ++ v) :=
  ⟨[], by simpa using hv⟩

/-- Empty-side gluing on the right. -/
theorem glue_empty_right {u : List ℕ} (hu : Smooth u) :
    ∃ w : List ℕ, Smooth (u ++ w ++ []) :=
  ⟨[], by simpa using hu⟩

/-- The explicit hard pair from the exact search:
`u = 11211` and `v = 1121121` are joined by `w = 2212112122`
(no joining word of length at most `8` exists, by the search;
that minimality is not formalised here). -/
theorem explicit_glue :
    Smooth ([1, 1, 2, 1, 1] ++ [2, 2, 1, 2, 1, 1, 2, 1, 2, 2]
      ++ [1, 1, 2, 1, 1, 2, 1]) := by
  apply smooth_of_deriv (by decide)
  apply smooth_of_deriv (by decide)
  apply smooth_of_deriv (by decide)
  apply smooth_of_deriv (by decide)
  apply smooth_of_deriv (by decide)
  apply smooth_of_deriv (by decide)
  exact smooth_empty

theorem main_subcase :
    (∀ w : List ℕ, Smooth w → Smooth (deriv w)) ∧
    Smooth ([1, 1, 2, 1, 1] ++ [2, 2, 1, 2, 1, 1, 2, 1, 2, 2]
      ++ [1, 1, 2, 1, 1, 2, 1]) :=
  ⟨fun _ h => smooth_deriv h, explicit_glue⟩

#print axioms smooth_deriv
#print axioms smooth_of_deriv
#print axioms glue_empty_left
#print axioms explicit_glue
#print axioms main_subcase

end SmoothWords
