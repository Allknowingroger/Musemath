# Planar XY BKT temperature — certified enclosure [0, 5673/5000]

Quantity: `T_c = 1/beta_c` for the nearest-neighbour XY model on
`Z^2` with unit coupling, where `beta_c` is the supremum of the
inverse temperatures at which `<sigma_0 . sigma_x>_beta` decays
exponentially in `|x|`, as defined in the brief.

## Result (explicitly non-progress)

`0 <= T_c <= 5673/5000`, i.e. `[0, 1.1346]`. Progress in the brief
means a positive lower end (an explicit certified `beta` beyond
which correlations do not decay exponentially) or an upper end below
`1/ln(1+sqrt(2)) ~= 1.13459`; neither holds here. Both ends are the
brief's explicitly allowed cited ends; the only bound proved here is
the far weaker `T_c <= 8` below.

## Ends of the claimed interval

- Lower end `0`: the brief states that Frohlich and Spencer (1981)
  proved `0 < beta_c < infinity`, so `T_c = 1/beta_c > 0`, in
  particular `T_c >= 0`. The brief explicitly allows `0` as the
  lower end. Cited, not proved here.
- Upper end `5673/5000 = 1.1346`: the brief's allowed
  Aizenman–Simon comparison bound. Cited, not proved here.

## Own weaker bound: exponential decay at beta = 1/8, so T_c <= 8

This is the easy (high-temperature) half, proved here via the
Dobrushin uniqueness criterion; it is much weaker than the cited
`1.1346` and is not what the claim rests on.

Fix a site `v` and its four neighbours. Given the neighbour angles,
the conditional density of `phi_v` with respect to the uniform
measure on the circle is proportional to

`exp(beta * sum_{w ~ v} cos(phi_v - phi_w))`.

Change one neighbour angle from `a` to `a'`, keeping the other three
fixed. The exponent changes by
`beta * [cos(phi - a) - cos(phi - a')]`, which lies in
`[-2 beta, 2 beta]` for every `phi`. Hence the ratio of the two
conditional densities lies in `[exp(-4 beta), exp(4 beta)]` (the
normalisation contributes a further factor in
`[exp(-2 beta), exp(2 beta)]`). A standard estimate then bounds the
total variation distance between the two conditionals by
`tanh(2 beta)`: if a density ratio lies in `[exp(-M), exp(M)]`, the
total variation distance is at most `(exp(M)-1)/(exp(M)+1) =
tanh(M/2)`, here with `M = 4 beta`.

So every Dobrushin interdependence coefficient satisfies
`c_{v,w} <= tanh(2 beta)` for `w ~ v` and `c_{v,w} = 0` otherwise.
At `beta = 1/8`, `c_{v,w} <= tanh(1/4) < 1/4` (since `tanh t < t`
for `t > 0`), so each row sum over the four neighbours is `< 1`.
By the Dobrushin uniqueness criterion and its standard exponential
decay of correlations under this condition (see e.g. Georgii,
*Gibbs Measures and Phase Transitions*, Ch. 8), the infinite-volume
Gibbs state is unique at `beta = 1/8` and covariances of bounded
local functions decay exponentially in the distance. The free
boundary condition limit in the brief is rotation invariant, so
`<sigma_0> = 0` and
`<sigma_0 . sigma_x> = sum_i Cov(sigma_0^i, sigma_x^i)`
decays exponentially in `|x|` at `beta = 1/8`. Therefore
`beta = 1/8` belongs to the set whose supremum is `beta_c`, so
`beta_c >= 1/8` and `T_c <= 8`. `run.py` checks the exact rational
arithmetic `2*(1/8) = 1/4`, `4*(1/4) = 1` (with strictness from
`tanh(1/4) < 1/4`) and `1/(1/8) = 8`.

## Error analysis

There is no numerical error to analyse: the claimed ends are exact
rationals (`0` and `5673/5000 = 1.1346`) taken from the brief's
allowed cited bounds, and the own Dobrushin bound uses only the
analytic inequality `tanh t < t` for `t > 0` plus exact rational
arithmetic in `run.py`, which then prints the interval.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for physics
carries no open-PR count, so crowding is unverified.
