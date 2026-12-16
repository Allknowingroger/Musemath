# Flagged Hesse POVM — the ten effects form a POVM

**Explicitly non-progress.** This does not answer, or improve any
bound on, whether the flagged Hesse POVM has the smallest
projective-simulability visibility threshold among ququart POVMs.
No projective-simulability statement is proved.

What `FlaggedHessePOVM.lean` proves, sorry-free, is that the ten
effects in the brief really do form a POVM on `ℂ^4`. With
`ω = (-1 + i√3)/2` (so `ω^2 + ω + 1 = 0`), the nine Hesse vectors are

```text
z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3},   r, k ∈ {0, 1, 2},
```

embedded in `ℂ^4` with fourth coordinate `0`; the nine Hesse effects
are `z_{r,k} z_{r,k}† / 6` and the tenth (flag) effect is `e_3 e_3†`.

- Each Hesse effect is positive semidefinite
  (`hesseEffect_posSemidef`), as is the flag effect
  (`flagEffect_posSemidef`).
- Each Hesse effect has trace `1/3` (`hesseEffect_trace`); the flag
  effect has trace `1` (`flagEffect_trace`). Total trace
  `9 · (1/3) + 1 = 4`, as required on `ℂ^4`.
- The ten effects sum to the identity (`sum_effects`).
- Depolarising at visibility `v ∈ [0, 1]` preserves positive
  semidefiniteness (`depol_posSemidef`) and the trace of each of
  these effects (`depol_hesseEffect_trace`, `depol_flagEffect_trace`).

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]`. Lean contract: one
Lean file, no claim.json.

Crowding unverified (physics desk metadata has no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
no upstream code read/copied; no Builds-on. Independent work.
