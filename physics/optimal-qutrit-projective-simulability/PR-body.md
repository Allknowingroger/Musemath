# Physics result: optimal-qutrit-projective-simulability

**Explicitly non-progress.** Depolarised-POVM frame only; whether
every qutrit POVM becomes projective-simulable at visibility
`c = (1 + 4 cos (π / 9)) / 6` is untouched. No
projective-simulability statement is proved.

The Lean file proves `(1 + 2√3) / 6 < c < 5 / 6` (hence
`0 < c < 1`), and that for any finite family of positive
semidefinite `3 × 3` complex matrices summing to the identity, the
depolarised effects `c • Eₐ + ((1 - c) * (Tr Eₐ).re / 3) • I₃` are
again positive semidefinite, have the same trace as `Eₐ`, and sum
to `I₃`.

- File: `QutritDepolarisedPOVM.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Prepared only — not submitted upstream.
