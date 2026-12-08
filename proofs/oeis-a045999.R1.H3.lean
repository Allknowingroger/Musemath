import OMAReductions.R_oeis_a045999_R1
import Mathlib.Tactic.Basic

-- Step oeis-a045999.R1.H3: hypothesis H3 of reduction oeis-a045999.R1
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found the problem
-- brief reporting this target already solved by @damred via
-- PR #223050, and this proof file is already present on upstream
-- main. The upstream proof body was not read or copied; this is
-- our own proof.
--
-- H3 := ∀ t, ∃ m, 0 < m ∧ (word (t + 1)).length = 2 * m
--
-- Proof: `scanRuns` emits exactly one pair per run, so
-- `describe w` has even nonzero length for nonempty `w`, and
-- every `word t` is nonempty by induction.

namespace OeisA045999H3

open OMA.S_oeis_a045999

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
    have h0 : (word (t + 1)).length = 0 := by rw [hempty]; rfl
    rw [show word (t + 1) = describe (word t) from rfl, hlen] at h0
    omega

/-- Hypothesis `H3` of reduction `oeis-a045999.R1`: every
length from index `1` onwards is even and nonzero. -/
theorem h3 :
    ∀ t : Nat, ∃ m : Nat, 0 < m ∧ (word (t + 1)).length = 2 * m := by
  intro t
  exact describe_length (word_ne_nil t)

end OeisA045999H3

theorem OMA.solution : OMA.R_oeis_a045999_R1.H3 :=
  OeisA045999H3.h3
