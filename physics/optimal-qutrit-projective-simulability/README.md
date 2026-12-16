# Optimal qutrit visibility — depolarising a qutrit POVM

**Explicitly non-progress.** This does not answer whether every
qutrit POVM becomes projective-simulable at visibility
`c = (1 + 4 cos (π / 9)) / 6`. No projective-simulability statement
is proved.

What `QutritDepolarisedPOVM.lean` proves, sorry-free, is the
elementary frame around that question:

- The constant satisfies `(1 + 2√3) / 6 < c < 5 / 6` (`c_bounds`),
  hence `0 < c < 1`, using `cos (π / 6) = √3 / 2 < cos (π / 9) < 1`.
- For any finite family of positive semidefinite `3 × 3` complex
  matrices summing to the identity, the depolarised effects
  `c • Eₐ + ((1 - c) * (Tr Eₐ).re / 3) • I₃` are again positive
  semidefinite (`depol_posSemidef`), have the same trace as `Eₐ`
  (`depol_trace`), and sum to `I₃` (`depol_povm`): depolarisation
  at visibility `c` sends qutrit POVMs to qutrit POVMs.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (physics desk metadata has no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
no upstream code read/copied; no Builds-on. Independent work.
