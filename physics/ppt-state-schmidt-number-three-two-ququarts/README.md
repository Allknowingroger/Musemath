# PPT state of two ququarts with Schmidt number three — diagonal subcase

Explicitly **non-progress** Lean subcase. Whether a PPT density matrix
on ℂ⁴ ⊗ ℂ⁴ with Schmidt number at least three exists is untouched.

`DiagonalPPTQuquarts.lean` proves, for states indexed by
`Fin 4 × Fin 4` with partial transpose
`⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩`:

- every diagonal state with nonnegative weights summing to one is
  positive semidefinite (`diagState_posSemidef`), Hermitian, and of
  trace one (`diagState_trace`);
- it is fixed by the partial transpose (`pt_diagState`), hence PPT
  (`diagState_ppt`);
- it is the explicit convex combination of the computational
  product-basis projectors (`diagState_eq_sum_basisProj`) — Schmidt
  number at most one in explicit form;
- for contrast, the maximally entangled projector onto
  `(e₀₀+e₁₁+e₂₂+e₃₃)/2` is positive semidefinite
  (`bellProj_posSemidef`) of trace one (`bellProj_trace`), but its
  partial transpose has quadratic form `-1/2` on `e₀₁ - e₁₀`
  (`pt_bellProj_quad`), so it is not PPT (`bellProj_not_ppt`).

Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`. One Lean file, no
claim.json (Lean contract).

Crowding unverified (desk metadata for physics carries no open-PR
count), othersWorking 0 at lease. Handoff/review bodies not read or
used; no upstream code read or copied; independently written.
Nothing submitted upstream (Musemath entry 185 queued behind
entries 160–184).
