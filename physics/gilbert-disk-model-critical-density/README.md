# Gilbert disk critical density: lambda_c <= 2.173

Claim: `0.7698 <= lambda_c <= 2.173`, where `lambda_c` is the critical
intensity of the planar Poisson process with connection distance 1.
The lower endpoint is the published Kong-Yeh bound (arXiv:math/0610751).
The upper endpoint is proved by the coupling below; `run.py` verifies
the one numerical inequality in interval arithmetic.

## Coupling to triangular-lattice bond percolation

Fix a triangular lattice `T` in the plane with side length 1. For each
bond `e` of `T`, let `D_e` be the closed disk of radius `1/4` centred
at the midpoint of `e`. Distinct bond midpoints of `T` are at distance
at least `1/2` from each other (the midpoints form a kagome lattice
with nearest-neighbour distance `1/2`), so the disks `D_e` have
disjoint interiors.

Declare bond `e` open when `D_e` contains at least one point of the
Poisson process `X_lambda`. By disjointness the bonds are independent,
each open with probability

    q = 1 - exp(-lambda * area(D_e)) = 1 - exp(-lambda*pi/16).

Now suppose bonds `e` and `f` share a vertex of `T` and both are open,
with Poisson points `x in D_e` and `y in D_f`. The midpoints of `e`
and `f` are at distance `1/2`, so by the triangle inequality

    |x - y| <= 1/4 + 1/2 + 1/4 = 1,

i.e. `x` and `y` are joined in the Gilbert graph. Consequently, an
infinite open bond cluster in `T` yields infinitely many Poisson
points in one Gilbert component (points for distinct bonds are
distinct almost surely, since the disks are disjoint), so the Gilbert
graph percolates whenever bond percolation on `T` does.

The bond threshold of the triangular lattice is exactly
`2*sin(pi/18) = 0.347296...` (Sykes-Essam). Hence Gilbert percolation
occurs for every `lambda` with `1 - exp(-lambda*pi/16) > 2*sin(pi/18)`,
i.e. for `lambda > -16*log(1 - 2*sin(pi/18))/pi = 2.172819...`.
In particular `lambda_c <= 2.173`, and `run.py` certifies
`1 - exp(-2.173*pi/16) - 2*sin(pi/18) > 0` with `mpmath` interval
arithmetic at 50 digits (the margin is about `1.8e-5`).

## Disclosure

This is a simple coupling bound. It improves the brief's stated
analytic upper bound 3.372, but the problem is crowded: at the time of
writing there were 11 open PRs for it, and a search result returned
the body of PR #254201 claiming `[0.7698, 2.092]` by a mesh
stochastic-domination method. That body was seen; no code was read or
copied, and the present argument is independent and elementary.
