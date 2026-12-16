# Exact two-copy cloning game — Bell projector frame

**Explicitly non-progress.** This does not determine the exact
supremum of the four-challenge average pass probability
`(1/4) ∑_x Tr (P_x W_x ρ W_x†)` over all finite dimensions, states
and response unitaries. That question is untouched.

What `BellProjector.lean` proves, sorry-free, is the single-pair
frame: in coordinates `00, 01, 10, 11` (indexed by `Fin 4`), the
Bell projector `|Φ⁺⟩⟨Φ⁺|` for `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`

- is positive semidefinite (`bellProj_posSemidef`) and Hermitian
  (`bellProj_isHermitian`);
- has trace one (`bellProj_trace`) and is idempotent
  (`bellProj_idempotent`);
- has expectation in `[0, 1]` in any positive semidefinite
  trace-one density matrix (`expectation_mem`, via the quadratic
  forms on `|00⟩ ± |11⟩` and nonnegativity of the other diagonal
  entries);
- hence an average of four such pass probabilities lies in
  `[0, 1]` (`average_mem`).

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (physics desk metadata has no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
no upstream code read/copied; no Builds-on. Independent work.
