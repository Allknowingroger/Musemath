# 2D plane Couette global stability — certified [0, 1/19], non-progress

Quantity: `κ(L) = 1/Re_G(L)` at `L = 1659/1000`, where `Re_G(L)` is
the supremum of `R` such that 2D plane Couette flow (period `L` in
`x`, walls at `y = ±1/2`, full-gap/full-velocity-difference units,
`Re = 1/ν`) is globally stable at every `Re ∈ (0, R]`, and
`κ = 0` if `Re_G = +∞`, as defined in the brief.

## Claim

`κ ∈ [0, 1/19]`, explicitly **non-progress**: progress would be an
upper end below `1/R_*` with `R_* ≈ 197.639` (stability proved up
to some `R > R_*`), or a positive lower end. Neither holds here:
`1/19` is far weaker than `1/197.639`, and the lower end is `0`,
as the brief allows (`κ ≥ 0` by definition).

## Upper end: elementary energy method

For a perturbation `u = (u₁, u₂)` (divergence-free, `L`-periodic in
`x`, `u = 0` at `y = ±1/2`) obeying

`∂_t u + y ∂_x u + (u₂, 0) + (u·∇)u = -∇p + (1/Re) Δu`,

the energy `E = ½‖u‖²` (L² norm over the domain) satisfies the
standard identity: the transport terms `y ∂_x u` and `(u·∇)u` and
the pressure term contribute nothing (integration by parts,
periodicity in `x`, `u = 0` at the walls, `∇·u = 0`), leaving

`dE/dt = -∫ u₁u₂ - (1/Re)‖∇u‖²`.

Now `|∫ u₁u₂| ≤ ½‖u‖²` by AM–GM (`|u₁u₂| ≤ (u₁²+u₂²)/2`
pointwise), and Poincaré's inequality in `y` on the width-1
interval with Dirichlet ends gives `‖∂_y u‖² ≥ π²‖u‖²`, hence
`‖∇u‖² ≥ π²‖u‖²`. Therefore

`dE/dt ≤ (½ - π²/Re)‖u‖² = (1 - 2π²/Re) E`.

For every `Re < 2π²` the right side is a negative multiple of
`E`, so `E` (hence `‖u(t)‖`) decays exponentially to 0 for every
initial perturbation: the flow is globally stable at every
`Re < 2π²`, so `Re_G ≥ 2π²` and `κ ≤ 1/(2π²)`. Since
`π > 31415/10000`, exact rational arithmetic (`run.py`) gives
`2π² > 19`, i.e. `κ < 1/19`, and in particular `κ ≤ 1/19`.

This is exactly the brief's explicitly allowed elementary bound
(`Re_G ≥ 2π²`, upper end `1/19`); it does not approach the
rigorous threshold `R_* ≈ 197.639` or Orr's energy threshold
`Re_E ≈ 177.2` quoted in the brief, and no positive lower end is
claimed — whether `κ = 0` (global stability at every `Re`) is
untouched.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).
