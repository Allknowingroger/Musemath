# oeis-a079321.R1.H1 — subcases (explicitly non-progress)

Target H1: for `25 ≤ n ≤ 1000`,
`¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime`.

Proved in `A079321Subcases.lean`, independently written:

- `composite_of`: divisor criterion — if the modular product recursion
  `R n p` (proved equal to `F n % p`, where `F n = ∏ k ∈ Icc 1 n, k ^ k`)
  equals `p - 1` and `1 < p ≤ n ^ n`, then `F n + 1` is not prime.
- `prime_dvd_gt`: every prime divisor of `F n + 1` exceeds `n`.
- `table_composite` / `table_H1`: compositeness for 29 values of `n` in
  `25..100` (26, 27, 29, 30, 32, 34, 39–42, 45, 46, 48, 49, 52, 58, 59,
  65, 66, 69, 70, 73, 74, 79, 84, 90, 93–95), each with an explicit small
  factor `p ≤ 983`, kernel-checked by `decide` on the modular recursion
  (no `native_decide`; `maxRecDepth` raised for the table theorem).

The full range `25..1000` is untouched (29 of 976 values); this is
explicitly non-progress. A bounded factor search found no factor
`≤ 200000` for many `n` in range (e.g. `n = 25`), so no cheap full-range
table route was available.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` from
Musemath exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms`
standard only `[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Crowding unverified: desk metadata for this route carries no open-PR
count; othersWorking 0 at scout and at lease. Handoff/review bodies not
read or used; no upstream code read/copied; no Builds-on. Scout route
disclosed in STATUS: remaining queue candidates scouted by explicit
`problem=` leases, metadata only, scout leases released; this problem
leased explicitly. Nothing submitted upstream; no fork/`gh`.
