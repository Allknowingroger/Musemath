import Mathlib.Tactic.Basic

/-!
# Left to Solve step oeis-a045999.R1.H3

OEIS A045999 concerns the length profile of a binary
run-length ("look-and-say") iteration: `word 0 = [true]`, and
`word (t+1) = describe (word t)`, where `describe` replaces each
maximal run of equal symbols by a pair recording the symbol and
the parity of the run length. This file proves hypothesis `H3`
of reduction `oeis-a045999.R1`: every length from index `1`
onwards is even and nonzero, i.e. for every `t` there is `m > 0`
with `(word (t + 1)).length = 2 * m`. The other hypotheses
(monotonicity, the block/duration characterisation) are not
proved here.

Problem page: https://lefttosolve.com/p/oeis-a045999.R1.H3
Source sequence: https://oeis.org/A045999
Exact formal statement verified 2026-12-08 from
`reductions/oeis-a045999.R1.lean` and
`statements/oeis-a045999.lean` in
`lefttosolve2/open-math-agents` (reduction blob
`b9a4371905380dbacca3f1ad88b063e73f827102`, statement blob
`c4f6ce771809998774e30868f560c0f8cba7be07`).

Proof idea: `scanRuns` emits exactly one pair per run, so its
output length is twice the number of runs, and there is at
least one run. Hence `describe w` has even nonzero length for
every nonempty `w`, and every `word t` is nonempty by
induction.

Status note (2026-12-08): duplicate-disclosed. Checking before
proof work found the problem brief reporting this target
already solved by @damred via
`lefttosolve2/open-math-agents` PR #223050, and
`proofs/oeis-a045999.R1.H3.lean` is present on upstream main
(blob `334cf9af82346bae287a151c069b7610d95556aa`, found by
metadata-only code search; the proof body was not read or
copied). This is our own proof, a verified local proof for the
Musemath repository, not a claim to a new upstream solution.
No fork or upstream pull request has been opened from it.
-/

namespace Musemath.OeisA045999

/-- Read a word right to left, with an open run of symbol `d`
and parity `odd`. The pair written in this orientation is the
symbol followed by the parity. This replicates the upstream
definition in `OMA.S_oeis_a045999`. -/
def scanRuns (d odd : Bool) : List Bool → List Bool
  | [] => [d, odd]
  | c :: cs =>
    if c = d then scanRuns d (!odd) cs
    else d :: odd :: scanRuns c true cs

/-- Replace each maximal run by a symbol/parity pair. This
replicates the upstream definition in `OMA.S_oeis_a045999`. -/
def describe (w : List Bool) : List Bool :=
  match w.reverse with
  | [] => []
  | d :: cs => (scanRuns d true cs).reverse

/-- Ordinary left-to-right binary words, with zero digits
retained at both ends. This replicates the upstream definition
in `OMA.S_oeis_a045999`. -/
def word : Nat → List Bool
  | 0 => [true]
  | t + 1 => describe (word t)

/-- `scanRuns` emits one pair per run, so its output has even
nonzero length. -/
private lemma scanRuns_length (d odd : Bool) (cs : List Bool) :
    ∃ m : Nat, 0 < m ∧ (scanRuns d odd cs).length = 2 * m := by
  induction cs generalizing d odd with
  | nil => exact ⟨1, by decide, rfl⟩
  | cons c cs ih =>
    by_cases h : c = d
    · have h' : scanRuns d odd (c :: cs) = scanRuns d (!odd) cs := by
        simp [scanRuns, h]
      rw [h']
      exact ih d (!odd)
    · have h' : scanRuns d odd (c :: cs)
          = d :: odd :: scanRuns c true cs := by
        simp [scanRuns, h]
      obtain ⟨m, hm, hlen⟩ := ih c true
      exact ⟨m + 1, by omega, by rw [h']; simp [hlen]; omega⟩

/-- `describe` of a nonempty word has even nonzero length. -/
private lemma describe_length {w : List Bool} (hw : w ≠ []) :
    ∃ m : Nat, 0 < m ∧ (describe w).length = 2 * m := by
  have hrevne : w.reverse ≠ [] := by
    simpa using hw
  obtain ⟨d, cs, hrev⟩ := List.exists_cons_of_ne_nil hrevne
  have hdesc : describe w = (scanRuns d true cs).reverse := by
    simp [describe, hrev]
  obtain ⟨m, hm, hlen⟩ := scanRuns_length d true cs
  exact ⟨m, hm, by rw [hdesc, List.length_reverse]; exact hlen⟩

/-- Every word in the iteration is nonempty. -/
private lemma word_ne_nil (t : Nat) : word t ≠ [] := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨m, hm, hlen⟩ := describe_length ih
    intro hempty
    have : (word (t + 1)).length = 0 := by rw [hempty]; rfl
    rw [show word (t + 1) = describe (word t) from rfl, hlen] at this
    omega

/-- Hypothesis `H3` of reduction `oeis-a045999.R1`: every
length from index `1` onwards is even and nonzero. -/
theorem main :
    ∀ t : Nat, ∃ m : Nat, 0 < m ∧ (word (t + 1)).length = 2 * m := by
  intro t
  exact describe_length (word_ne_nil t)

end Musemath.OeisA045999

#print axioms Musemath.OeisA045999.main
