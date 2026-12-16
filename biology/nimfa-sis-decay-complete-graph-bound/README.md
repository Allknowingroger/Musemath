# NIMFA SIS decay — regular-graph equality case (iteration 37)

Problem: `nimfa-sis-decay-complete-graph-bound` (Lean contract).
Lease prefix `d880c30e`. Crowding: 5 open PRs (#19, #76, #248, #254,
#832), submittedRecently 5, 0 handoffs, 5 reviews. Handoff/review
bodies not read or used; no upstream code read or copied; no Builds-on.
Duplicate-disclosed: open work may already certify this or stronger.

## Result (exact subcase, explicitly non-progress)

`NimfaRegular.lean` proves, sorry-free:

1. `uniformSolution_isSolution`: for any adjacency matrix `A` with every
   row sum equal to `d` (regular graph) and rate `τ` with `τ * d = 1`,
   the uniform vector `vᵢ(t) = 1 / (1 + t)` satisfies the NIMFA ODE
   `vᵢ'(t) = -vᵢ(t) + τ (1 - vᵢ(t)) ∑ⱼ Aᵢⱼ vⱼ(t)` exactly
   (`HasDerivAt` at every `t ≠ -1`), with `vᵢ(0) = 1`.
2. `uniformSolution_average`: its average is exactly `1 / (1 + t)`, so
   the conjectured bound `y(t) ≤ 1 / (1 + t)` is attained with equality
   on regular graphs (in particular `K_N`, as the brief states).
3. `le_inv_one_add_of_deriv_le_neg_sq`: scalar comparison lemma — any
   positive differentiable `y` on `[0, t]` with `y(0) = 1` and
   `y'(s) ≤ -(y s)^2` satisfies `y t ≤ 1 / (1 + t)`.

## Scope caveats (not claimed)

- The general conjecture (all graphs at threshold `τ = 1/λ₁(A)`,
  `y(t) ≤ 1/(1+t)`) is **not** proved; this is non-progress against it.
- `λ₁(A) = d` for regular graphs is not formalised; the hypothesis is
  stated as `τ * d = 1`.
- ODE uniqueness is not formalised: item 1 exhibits an exact solution
  with the all-infected initial condition, it does not prove it is
  the unique solution.
- The pointwise inequality `y'(s) ≤ -(y s)^2` for general graphs is
  not proved and not claimed; item 3 only isolates that analytic step.

## Verification

Lean v4.33.1 (pinned toolchain), Mathlib v4.33.1, compiled with
`lake env lean` from the Musemath workspace (same pinned versions as
the biology repo): exit 0, no `sorry`/`admit`/`native_decide`.
`#print axioms` for all three theorems:
`[propext, Classical.choice, Quot.sound]` (standard only).
Full log: `checker-output-37.txt` in the biology workspace.
