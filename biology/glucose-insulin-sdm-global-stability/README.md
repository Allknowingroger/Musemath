# Glucose–insulin SDM — exact equilibrium and loop-gain algebra (iteration 42)

Problem: `glucose-insulin-sdm-global-stability` (prove the positive
equilibrium of `G' = b - eG - aGI`, `I' = d f(G(t-τ)) - cI`,
`f(x) = x^γ/(α^γ + x^γ)`, is GAS at the fitted parameters of
subjects 7 and 27). Lean contract.

**Explicitly non-progress.** This does not prove global or local
asymptotic stability at the fitted parameters or anywhere else, and
exhibits no periodic orbit. Duplicate-disclosed: 6 open PRs
(#40, #80, #120, #446, #535, #585); handoff/review bodies not read
or used; no upstream code read or copied; no Builds-on.

## What is proved (`GlucoseInsulinEquilibrium.lean`, sorry-free)

All parameters positive, `γ > 0` (the brief has `γ > 1`).

1. `hill_pos`, `hill_lt_one`, `hill_self`, `one_sub_hill`,
   `hill_strictMonoOn` — `0 < f x < 1` for `x > 0`, `f α = 1/2`,
   `1 - f x = 1 / (1 + (x/α)^γ)`, `f` strictly increasing on
   positive inputs.
2. `hasDerivAt_hill` — `f` is differentiable at `x > 0` with
   `f' x = γ f x (1 - f x) / x`.
3. `equilibrium_exists`, `equilibrium_unique` — there is a unique
   positive equilibrium `(G, I)`: `b = eG + aGI`, `cI = d f G`
   (existence by IVT on `G ↦ eG + aG(d/c) f G`).
4. `equilibrium_bounds` — every positive equilibrium satisfies
   `b / (e + ad/c) < G < b / e` and `I < d / c`.
5. `loop_gain_identity` — at equilibrium
   `a G d f' G = γ a c I (1 - f G)`.
6. `palumbo_condition_iff` — the Palumbo–Panunzi–De Gaetano
   condition `γ a I (1 - f G) ≤ e + aI` (the brief's
   `γ a I / (1 + (G/α)^γ) ≤ e + aI`) is equivalent to
   `a G d f' G ≤ c (e + aI)`: linearised loop gain `a G d f' G / c`
   at most the glucose clearance rate `e + aI`.

Not claimed: GAS or local stability for any delay or parameters
(including subjects 7 and 27); characteristic equation or Hopf
analysis; existence of periodic orbits; anything about the fitted
parameter values (no numerics are claimed).

## Verification

Lean v4.33.1 / Mathlib v4.33.1 (pinned), `lake env lean` exit 0
in ~8 s, no sorry/admit/native_decide, `#print axioms` =
[propext, Classical.choice, Quot.sound] for all eleven theorems.
See `checker-output-42.txt` in the workspace root.
