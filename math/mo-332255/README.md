# mo-332255 — subcases (explicitly non-progress)

Target (open): for every prime `p > 5` there are a prime `q < p` and `m` with
`m ^ 2 < p` and `q * m ^ 2 ≡ 1 [MOD p]` — the inverse of `q` modulo `p` is an
integer square below `p`.

Proved in `Mo332255Subcases.lean`, independently written:

- `finite_range`: the target for all primes `5 < p ≤ 300`, via an explicit
  59-entry witness table `(p, q, m)`; table properties and coverage of all
  primes in range are kernel-checked by `decide` (no `native_decide`).
  (Range reduced from 1000 after the coverage `decide` ran out of memory;
  disclosed, not hidden.)
- `of_dvd`: divisor criterion — `p ∣ q * m ^ 2 - 1` with `q` prime, `q < p`,
  `m ^ 2 < p` gives a witness.
- `of_dvd_four`: the `m = 2` criterion `p ∣ 4 * q - 1`.
- `family`: if `q` is prime, `1 < m`, and `p = q * m ^ 2 - 1` is prime, then
  `p > 5` and `q, m` witness the target for `p`.

The general conjecture is untouched; this is explicitly non-progress.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` from
Musemath exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]` for all headline theorems.
Lean contract: one Lean file, no claim.json.

Crowding unverified: desk metadata for this route carries no open-PR count;
othersWorking 0 at lease. Handoff/review bodies not read or used; no upstream
code read/copied; no Builds-on. Scout route disclosed in STATUS: remaining
queue candidates from 2026-12-10 mostly returned `not_found_or_solved` /
`reported_solved_elsewhere`; desk deals were research-level known problems,
released; mo-332255 leased explicitly. Nothing submitted upstream; no
fork/`gh`.
