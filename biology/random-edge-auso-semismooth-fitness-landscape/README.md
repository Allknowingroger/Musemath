# Random-Edge AUSO — expected-steps potential, exact linear landscape

Iteration 44, Left to Solve biology problem
`random-edge-auso-semismooth-fitness-landscape` (Lean contract).

**Explicitly non-progress.** This does not improve either known bound
`2^{Ω(√(n log n))} ≤ E(n) ≤ O(1.8^n)` for the maximum expected
Random-Edge walk length on an acyclic unique sink orientation of the
`n`-cube, and does not decide whether `E(n) = 2^{o(n)}`. It formalises
the exact expected-remaining-steps potential in a finite acyclic
orientation certified by a height function `h` strictly decreasing
along out-edges:

- `expSteps`: defined by well-founded recursion on `h v`; `0` at a
  sink (`expSteps_sink`), otherwise `1` plus the average over
  out-neighbours (`expSteps_eq_of_nonempty`).
- `expSteps_nonneg`, `expSteps_le_height`: `0 ≤ expSteps v ≤ h v`;
  hence a height bound `h v ≤ N` gives `expSteps v ≤ N`
  (`expSteps_le_of_height_le`) — for the cube only the trivial
  path-length bound, weaker than the known `O(1.8^n)`.
- `expSteps_unique`: any function satisfying the same harmonic
  equation equals `expSteps`.
- Exact linear landscape on `{0,1}^n` (fitness = number of `1`s,
  out-neighbours flip one `0` to `1`): `expSteps_linear` — expected
  length from `v` is exactly the number of `0` coordinates;
  `expSteps_linear_le` — at most `n` from any start;
  `expSteps_linear_all_false` — exactly `n` from the all-`0` vertex,
  so the maximum over starts for this one landscape is `n`.

No AUSO-specific structure (unique sink on every face, semismoothness)
is used beyond acyclicity via the height function, and no bound for
general AUSOs beyond the trivial height bound is claimed.

Verification: Lean/Mathlib v4.33.1 pinned, `lake env lean` exit 0,
no sorry/admit/native_decide, all thirteen theorems depend only on
`[propext, Classical.choice, Quot.sound]`.

Duplicate-disclosed: 7 open PRs (#12, #91, #261, #441, #447, #690,
#1067); handoff/review bodies not read or used, no upstream code
read/copied, no Builds-on. Nothing submitted upstream.
