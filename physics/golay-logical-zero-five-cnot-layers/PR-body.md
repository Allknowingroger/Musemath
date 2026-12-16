# Physics result: golay-logical-zero-five-cnot-layers

**Explicitly non-progress.** Generator-shift linear algebra only;
whether five CNOT layers with at most 44 CNOTs can prepare the
Golay logical zero is untouched. No circuit is constructed and no
CNOT-count or depth lower bound is claimed.

The cyclic generator
`g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11` has support
`{0, 2, 4, 5, 6, 10, 11}`. The Lean file proves each of its twelve
shifts `x^j g(x)`, `0 ≤ j ≤ 11`, has weight `7`, lies in the 23
coordinates, and has highest coordinate `11 + j`. Distinct highest
coordinates make the twelve shifted codewords triangular, hence
linearly independent over `ZMod 2`, so the code they span in
`Fin 23 → ZMod 2` has dimension `12`.

- File: `GolayGenerator.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: minimum-symmetric-qubit-code and
sharp-quantum-bell-setting returned reported_solved_elsewhere at
scout and were not leased.

Prepared only — not submitted upstream.
