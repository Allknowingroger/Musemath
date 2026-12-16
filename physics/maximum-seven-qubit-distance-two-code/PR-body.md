# Physics result: maximum-seven-qubit-distance-two-code

**Explicitly non-progress.** Local Bloch bound only; the maximum
rank (24, 25 or 26) is untouched and no rank bound is claimed.

For one fixed qubit, with `X, Y, Z` its Pauli operators viewed
abstractly as pairwise anticommuting Hermitian involutions, and a
nonzero orthogonal projector `P` satisfying the Knill–Laflamme
detection equations `P * X * P = cX • P`, `P * Y * P = cY • P`,
`P * Z * P = cZ • P`, the Lean file proves the scalars are real and

```text
cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2 ≤ 1,
```

via a unit code vector and Cauchy–Schwarz applied to
`B = cX.re • X + cY.re • Y + cZ.re • Z`, using
`B * B = (cX.re ^ 2 + cY.re ^ 2 + cZ.re ^ 2) • 1`.
Hence at every qubit of a seven-qubit distance-two code the local
Bloch vector lies in the unit ball, and each detection scalar has
absolute value at most one.

- File: `SevenQubitBlochBound.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: exact-two-copy quantum cloning was leased first, then
released unused before any work (no cheap honest finite subcase);
a directory listing of a local clone tripped an execution-risk
notice and that clone was not used further.

Prepared only — not submitted upstream.
