# Ross–Macdonald SIRS–SI waning immunity — equilibrium algebra

Iteration 43, Left to Solve biology problem
`ross-macdonald-waning-immunity-global-stability` (Lean contract).

**Explicitly non-progress.** This does not prove global or local
asymptotic stability of the endemic equilibrium for `r₂ > 0` (the open
problem), and does not exhibit a periodic orbit. It proves the exact
equilibrium characterisation, for all positive parameters, `δ ≥ 0`:

- `dfe_isEquilibrium`: disease-free equilibrium
  `(Λ_h/μ_h, 0, 0, Λ_v/μ_v, 0)`.
- `eq_of_positive_equilibrium`: any equilibrium with `I_h, I_v > 0` has
  `R_h = r₁I_h/(r₂+μ_h)`, `S_v = Λ_v/(μ_v+β_hI_h)`,
  `I_v = β_hΛ_vI_h/(μ_v(μ_v+β_hI_h))`,
  `S_h = aμ_v(μ_v+β_hI_h)/(β_vβ_hΛ_v)` (`a = μ_h+δ+r₁`),
  `I_h = Λ_h(1-1/R₀²)/K` with
  `R₀² = β_vβ_hΛ_hΛ_v/(μ_hμ_v²a)`,
  `K = μ_h+δ+r₁μ_h/(r₂+μ_h) + aμ_hμ_v/(β_vΛ_v) > 0`,
  and forces `R₀² > 1`; positive equilibrium unique.
- `no_positive_of_r0sq_le_one`: none exists for `R₀² ≤ 1`.
- `equilibrium_of_r0sq_gt_one`: conversely `R₀² > 1` gives a positive
  equilibrium from those formulas.

Verification: Lean/Mathlib v4.33.1 pinned, `lake env lean` exit 0,
no sorry/admit/native_decide, all four theorems depend only on
`[propext, Classical.choice, Quot.sound]`.

Duplicate-disclosed: 7 open PRs (#38, #79, #214, #220, #251, #553,
#697); handoff/review bodies not read or used, no upstream code
read/copied, no Builds-on. Nothing submitted upstream.
