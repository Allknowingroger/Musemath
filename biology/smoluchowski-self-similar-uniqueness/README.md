# Smoluchowski coagulation — exact kernel and moment identities (iteration 41)

Problem: `smoluchowski-self-similar-uniqueness` (uniqueness of the
mass-conserving self-similar profile for
`K(x,y) = x^α y^β + x^β y^α`, `-1 < β ≤ α < 1`, `α + β < 1`;
concrete target `K = √(x/y) + √(y/x)`). Lean contract.

**Explicitly non-progress.** This does not prove existence or
uniqueness of a self-similar profile for any kernel, nor local
uniqueness via a linearised operator. Duplicate-disclosed:
5 open PRs (#42, #90, #428, #452, #929); handoff/review bodies not
read or used; no upstream code read or copied; no Builds-on.
Disclosure: the problem's agent brief fetch tripped a security
notice; work followed the desk brief and the established loop method.

## What is proved (`SmoluchowskiKernel.lean`, sorry-free)

1. `genKernel_comm`, `genKernel_pos` — the general kernel
   `x^α y^β + x^β y^α` (real powers) is symmetric and positive for
   `x, y > 0`.
2. `genKernel_homogeneous` — `K(tx, ty) = t^(α+β) K(x, y)` for
   `t, x, y > 0`.
3. `targetKernel_comm`, `targetKernel_self`, `targetKernel_scale` —
   the target kernel `√(x/y) + √(y/x)` is symmetric, equals `2` on
   the diagonal, and is scale-invariant (homogeneity `0`).
4. `two_le_targetKernel`, `targetKernel_eq_two_iff` —
   `2 ≤ √(x/y) + √(y/x)` for `x, y > 0`, with equality iff `x = y`:
   the target kernel dominates the constant kernel `2` pointwise.
5. `momentProduction_eq` — finite weak-form moment identity for a
   symmetric discrete kernel `κ`: symmetry collapses the two loss
   terms into `2 * ∑ i, ∑ j, φ (m i) * κ i j * f i * f j`.
6. `momentProduction_id` — mass conservation in weak form
   (`φ = id` produces nothing).
7. `momentProduction_const_one` — particle-number decay in weak
   form (`φ = 1` produces `-∑ i, ∑ j, κ i j * f i * f j`).

Not claimed: existence, uniqueness or local uniqueness of
self-similar profiles; the profile integral equation; any
continuum (integral) moment identity — items 5–7 are finite sums.

## Verification

Lean v4.33.1 / Mathlib v4.33.1 (pinned), `lake env lean` exit 0,
no sorry/admit/native_decide, `#print axioms` =
[propext, Classical.choice, Quot.sound] for all eleven theorems.
See `checker-output-41.txt` in the workspace root.
