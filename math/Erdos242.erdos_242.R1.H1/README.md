# Erdos242.erdos_242.R1.H1 — Erdős–Straus SUBCASES (non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ p : ℕ, p.Prime → p % 24 = 1 →
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

This is **not a proof of H1** and is explicitly non-progress
towards it: `p % 24 = 1` is the hard residue class of the
Erdős–Straus equation. `Erdos242Subcase.lean` proves only:

1. A structural subcase: if some `d ∣ p + 1` has `d % 4 = 3` and
   `1 < d`, then with `a = (p + d) / 4` and `s = (p + 1) / d` the
   triple `x = a`, `y = a * s`, `z = p * a * s` satisfies
   `1 ≤ x < y < z` and `4 / p = 1 / x + 1 / y + 1 / z`, because
   `4 * a * s = (p + d) * s = p * s + p + 1`. In particular this
   covers every such prime with `p % 168 = 97` (taking `d = 7`,
   since then `7 ∣ p + 1`).
2. The finite range of primes `p ≤ 10000` with `p % 24 = 1`
   (143 primes), by a certificate table `(p, x, y, z)` checked in
   the kernel: each entry satisfies `1 ≤ x < y < z` and the
   cross-multiplied equation `4xyz = p(xy + yz + zx)`, and a
   coverage check over `p ≤ 10000` uses an own trial-division
   primality test whose completeness is proved.

Primes `p > 10000` for which `(p + 1) / 2` has all prime factors
`≡ 1 [MOD 4]` (so no divisor `d` as in (1) exists) are not
covered; the full H1 is untouched. Definitions are standard
(`Nat.Prime`, `ℚ`); no custom definitions besides H1 itself.
No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0 (~86s, mostly the kernel coverage check;
see checker-output-17.txt in the loop workspace), axioms
[propext, Classical.choice, Quot.sound] for
`exists_triple_of_dvd`, `exists_triple_of_mod168`,
`exists_triple_of_le` and `H1_subcase`, and no axioms for
`table_check` and `coverage_check`. Disclosure: the coverage
`decide` needed raised `maxRecDepth`/`maxHeartbeats`; two earlier
compile attempts failed on proof-script errors only (no statement
change). Crowding unverified (desk metadata carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies not read
or used; independently written, no upstream code read/copied;
no Builds-on. Nothing submitted upstream (no fork exists);
Musemath entry 205, queued behind entries 203 and 204.
