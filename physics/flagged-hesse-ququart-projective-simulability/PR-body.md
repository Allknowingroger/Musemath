# Physics result: flagged-hesse-ququart-projective-simulability

**Explicitly non-progress.** POVM validity only; whether the
flagged Hesse POVM has the smallest projective-simulability
visibility threshold among ququart POVMs is untouched. No
projective-simulability statement is proved.

With `ω = (-1 + i√3)/2`, the nine Hesse effects are
`z_{r,k} z_{r,k}† / 6` for
`z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}`, `r, k ∈ {0,1,2}`,
and the tenth (flag) effect is `e_3 e_3†`. The Lean file proves each
effect is positive semidefinite, the Hesse effects have trace `1/3`,
the flag effect has trace `1`, and the ten effects sum to the
identity on `ℂ^4`. Depolarising at visibility `v ∈ [0, 1]` preserves
positive semidefiniteness and the trace of each of these effects.

- File: `FlaggedHessePOVM.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: a directory listing of a local clone tripped an
execution-risk notice and that clone was not used further.

Prepared only — not submitted upstream.
