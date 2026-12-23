# oeis-a230494.R1.H1 — subcases (explicitly non-progress)

Stated H1: for `1 < y`, prime `b`, `3 ≤ k`,
`2*y^2 - 1 = b^k` implies `y = 78`. Bounded audit
found no elementary full proof. Chosen under the
user's 2026-12-23 easy-problem steer (cheapest
tractable, modest scope). Honestly non-progress
subcases:

* the conclusion for every `1 < y ≤ 5000`, by a
  4999-entry certificate table `(y, m)` over
  `y = 2..5000` in twenty chunks of at most 250,
  kernel-checked validity and coverage: for
  `y ≠ 78`, `m^3 < 2*y^2-1 < (m+1)^3` (not a cube,
  ruling out `k = 3`), and for every prime
  `p ≤ 83`, if `p^4 ∣ 2*y^2-1` then the value is
  not `p^4` and `p ∤ (2*y^2-1)/p^4` (ruling out
  `k ≥ 4`, since then `b ≤ 84` is in the list);
* the instance `y = 78`, `b = 23`, `k = 3`;
* necessary conditions: `b` odd, `b^3 ≤ 2*y^2-1`.

`y > 5000` and the full H1 are untouched.
Definitions are standard (`Nat.Prime`).

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (36s, checker-output-67.txt
in the loop workspace), no
`sorry`/`admit`/`native_decide`,
`maxHeartbeats`/`maxRecDepth` raised and
`decide +kernel` disclosed, three push_neg
deprecation warnings. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range/instance_78/necessary_of_solution/
H1_subcase, [propext] table1_check, none
table1_cov. Compile: proof-script errors only,
fixed, no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 255 behind 254.
