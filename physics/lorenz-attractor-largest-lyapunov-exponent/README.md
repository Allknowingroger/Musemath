# Lorenz largest Lyapunov exponent — certified [0, 34], non-progress

Quantity: `λ₁`, the largest Lyapunov exponent of the SRB measure of
the Lorenz attractor at `σ=10`, `ρ=28`, `β=8/3` (natural logarithm
per unit time), as defined in the brief. Numerically `λ₁ ≈ 0.9056`.

## Claim

`λ₁ ∈ [0, 34]`, explicitly **non-progress**: progress means a
certified enclosure of width at most `0.1` (target `10⁻³`); this
width is `34`. The lower end `0` is as the brief allows. The upper
end is the crude bound the brief itself describes — the supremum of
the largest eigenvalue of the symmetrised Jacobian over a trapping
region — proved below. No positive lower end and no useful upper
end is claimed.

## Trapping region

For `ẋ=10(y−x)`, `ẏ=28x−y−xz`, `ż=xy−(8/3)z`, set
`V = x² + y² + (z−38)²` and `u = z−38`. Direct expansion (checked
exactly in `run.py`) gives

`V'/2 = xẋ + yẏ + uż = −10x² − y² − (8/3)u² − (304/3)u`.

Since `(4/3)(u+38)² ≥ 0` expands to
`(4/3)u² + (304/3)u + 5776/3 ≥ 0`, we have
`−(304/3)u ≤ (4/3)u² + 5776/3`, hence

`V'/2 ≤ −10x² − y² − (4/3)u² + 5776/3 ≤ −V + 5776/3`.

So `V' < 0` whenever `V > 5776/3`: every trajectory eventually
enters and stays in the ellipsoid `V ≤ 5776/3`, which therefore
contains the attractor. On it,
`|y|, |38−z| ≤ √(5776/3) = 76/√3 < 44`
(exact: `5776 < 3·44²`, checked in `run.py`).

## Upper end: logarithmic norm bound

The Jacobian and its symmetrisation are

```
J = [[-10, 10, 0], [28-z, -1, -x], [y, x, -8/3]],
S = (J+Jᵀ)/2 = [[-10, (38-z)/2, y/2], [(38-z)/2, -1, 0], [y/2, 0, -8/3]].
```

For a tangent vector `v(t)` along a trajectory on the attractor,
`d/dt log‖v‖ = vᵀSv/‖v‖² ≤ λ_max(S)`. By Gershgorin, using
`|38−z| < 44` and `|y| < 44` on the trapping region, every
eigenvalue of `S` is at most the largest row bound

`max(−10 + (|38−z|+|y|)/2, −1 + |38−z|/2, −8/3 + |y|/2)
  < max(34, 21, 58/3) = 34`.

Hence `‖DΦ_t‖ ≤ e^{34t}` along attractor trajectories and
`λ₁ = lim (1/t) log‖DΦ_t(p)‖ ≤ 34` for SRB-almost every `p`.
Together with the brief's allowed lower end `0`, `λ₁ ∈ [0, 34]`.

This is far weaker than the numerical value `0.9056` and does not
approach the width-`0.1` progress bar.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).
