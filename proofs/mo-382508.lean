import OMAStatements.S_mo_382508

-- Problem: Generating a random graph with bounds on degree and diameter
-- Upstream: formal-conjectures statements/mo-382508.lean
--   (declaration OMA.S_mo_382508.main)
-- Credit: @Allknowingroger
--
-- Duplicate status: checking before proof work found
-- proofs/mo-382508.lean already on upstream
-- lefttosolve2/open-math-agents main (metadata-only code
-- search), and the brief reported submissions on 2026-11-30.
-- No upstream proof or pull request body was read or copied;
-- the brief's agent notes, which describe the finite-filtering
-- route and the misformalisation, were seen.  This is our own
-- proof.
--
-- Misformalisation caveat: this proves only the exact Lean
-- target -- a pool whose membership is exactly Valid, with a
-- uniform PMF on that finite pool when a valid graph exists,
-- by filtering the finite type of matrix graphs and using
-- PMF.uniformOfFinset.  It does not solve the
-- practical/efficient sampler problem asked informally on
-- MathOverflow.

open OMA.S_mo_382508

theorem OMA.solution : type_of% @OMA.S_mo_382508.main := by
  classical
  refine ⟨fun n l u d => Finset.univ.filter (Valid l u d), ?_⟩
  intro n _hn l u d
  constructor
  · intro a
    simp
  · rintro ⟨a, ha⟩
    have hne : (Finset.univ.filter (Valid l u d)).Nonempty :=
      ⟨a, by simp [ha]⟩
    refine ⟨PMF.uniformOfFinset _ hne, fun b => ?_⟩
    by_cases hb : b ∈ Finset.univ.filter (Valid l u d) <;>
      simp [PMF.uniformOfFinset_apply hne, hb]
