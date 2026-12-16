# Physics result: refined-bmv-general-lower-bound

**Explicitly non-progress.** Elementary frame only; the refined
Bessis–Moussa–Villani lower bound
`A_{n,m}(e^H, e^K) ≥ Tr (e^(nH + mK))` for general positive
`n, m` and Hermitian `H, K` is untouched. No general lower-bound
statement is proved.

The Lean file proves, for Hermitian matrices over `ℂ` in any finite
dimension: `exp H` is Hermitian and positive semidefinite (via
`exp H = (exp (H/2))ᴴ * exp (H/2)`), `Tr (exp H)` is real and
nonnegative, the `(1,1)` word average
`(Re Tr (e^H e^K) + Re Tr (e^K e^H)) / 2` equals
`Re Tr (e^H e^K)` and is nonnegative, and in the commuting case the
`(1,1)` average equals `Tr (exp (H + K))` exactly.

- File: `RefinedBMVFrame.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Prepared only — not submitted upstream.
