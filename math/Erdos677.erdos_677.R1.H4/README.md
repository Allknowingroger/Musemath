# Erdos677.erdos_677.R1.H4 — subcases (explicitly non-progress)

Step H4: ∀ m n k, 5 ≤ k → m ≥ n + k →
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`
(`Finset.lcmInterval` is upstream-defined, not in Mathlib).

This evidence does **not** prove H4 and claims no progress.  With an
own-definition interval lcm `L n k = lcm {n, …, n+k-1}` (convention
disclosed; may differ by a shift from upstream), `Erdos677Subcases.lean`
proves sorry-free: interval elements divide `L n k`; `L n k ∣ L n (k+1)`;
`L n k ∣ (n+k-1)!` for `n ≥ 1`; distinctness `L m k ≠ L n k` when the
later interval contains a prime above the earlier interval's right
endpoint (the extra hypothesis H4 does not give); exact values
`L 1 5 = 60`, `L 6 5 = 2520`, `L 11 5 = 60060`, pairwise distinct.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0, no `sorry`/`admit`/`native_decide` (words appear
only in comments), `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline theorems.
One Lean file, no claim.json.  Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0 at lease).  Handoff/review
bodies not read or used; independently written, no upstream code
read/copied; no Builds-on.  Nothing submitted upstream.
