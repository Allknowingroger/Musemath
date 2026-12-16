# Prion model — positive-equilibrium characterisation (iteration 38)

Problem: `prion-general-incidence-global-stability` (Lean contract).
Lease prefix `480e4a84`. Crowding: 5 open PRs (#32, #78, #221, #245,
#453), submittedRecently 5, 3 handoffs, 8 reviews. Handoff/review
bodies not read or used; no upstream code read or copied; no Builds-on.
Duplicate-disclosed: open work may already certify this or stronger.

## Result (exact subcase, explicitly non-progress)

`PrionEquilibrium.lean` proves, sorry-free, for
`V' = λ - V(δ + f(W^(k p) Q) W^k Q)`,
`W' = γ W (f(W^(k p) Q) V - μ W)`, `Q' = μ Q (W - 1)` with
`f(I) = τ / (1 + ω Mₚ I)`, parameters `λ, δ, τ, μ, γ > 0`,
`ω, Mₚ ≥ 0` (no condition on `k, p`):

1. `eq_of_positive_equilibrium`: any equilibrium with `V, W, Q > 0`
   has `W = 1`,
   `V = (μ + λ ω Mₚ) / (τ + δ ω Mₚ)`,
   `Q = (R₀ - 1) / (τ / δ + ω Mₚ)` with `R₀ = λ τ / (δ μ)`, and
   forces `R₀ > 1`. Hence the positive equilibrium is unique when it
   exists, and none exists for `R₀ ≤ 1`.
2. `equilibrium_of_R0_gt_one`: conversely, if `R₀ > 1` those formulas
   give `V, Q > 0` and `(V, 1, Q)` is an equilibrium.

## Scope caveats (not claimed)

- Global (or local) asymptotic stability of the endemic equilibrium
  is **not** proved, in any parameter region; this is non-progress
  against the open problem (`p < 1` or `δ < μ`).
- No periodic orbit is exhibited.
- The ODE flow is not formalised; only the equilibrium equations
  (right-hand sides equal to zero) are treated.
- The equilibrium algebra is independent of `k = 1/γ` and `p` because
  `W = 1` forces `W^(k p) = W^k = 1`; nothing about the
  `p`-dependence of stability is claimed.

## Verification

Lean v4.33.1 (pinned toolchain), Mathlib v4.33.1, compiled with
`lake env lean` from the Musemath workspace (same pinned versions as
the biology repository): exit 0, no `sorry`/`admit`/`native_decide`
(grep clean), `#print axioms` for both theorems =
`[propext, Classical.choice, Quot.sound]` (standard only).
See `checker-output-38.txt`.
