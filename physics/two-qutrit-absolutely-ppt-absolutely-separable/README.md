# Two-qutrit absolutely PPT vs absolutely separable — maximally mixed subcase

Explicitly **non-progress**. The general question — are absolutely PPT
two-qutrit states absolutely separable? — is untouched.

`MaximallyMixedQutrit.lean` proves, for the single spectrum point
λ₁ = … = λ₉ = 1/9, that the maximally mixed state ρ = (1/9)•I on
ℂ³⊗ℂ³ (indexed by `Fin 3 × Fin 3`):

- is positive semidefinite (`rho_posSemidef`), Hermitian
  (`rho_isHermitian`) and of trace one (`rho_trace`);
- is invariant under every unitary conjugation `U ρ Uᴴ = ρ`
  (`conj_rho`, assuming `U * Uᴴ = 1`);
- has partial transpose (convention ⟨ij|ρΓ|kl⟩ = ⟨il|ρ|kj⟩) equal to
  itself (`pt_rho`), hence every unitary conjugate is PPT
  (`absolutely_ppt`);
- equals the uniform average of the nine computational product-basis
  projectors (`rho_eq_average_basisProj`), each positive semidefinite
  (`basisProj_posSemidef`), so every unitary conjugate has that same
  separable form (`absolutely_separable_form`).

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (desk metadata for physics carries no open-PR
count); othersWorking 0 at lease. Handoff/review bodies not read or
used; no upstream code read or copied; independently written.
