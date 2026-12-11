# cubic-lattice-dimer-constant: certified enclosure

Problem: https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant

Claim: `0.44484488 <= ell_3 <= 0.4576`. The upper end is the
one-sided allowance stated in the problem brief (Lundow 2001,
`ell_3 <= 0.457547 < 0.4576`). The lower end is computed by
`run.py` as follows; it improves on the brief's progress threshold
0.441075 and on Lavi's published 0.444775842629... by evaluating
his integral bound with the exact quadratic root and the full
logarithm instead of a polynomial minorant and a truncated series.

## Derivation of the integral bound

Notation follows Y. Lavi, "An analytic lower bound for the
cubic-lattice dimer constant" (6 Oct 2026,
https://yair-lavi.com/publications/analytic-cubic-dimer-lower-bound/paper.pdf),
which builds on Csikvari, "Matchings in vertex-transitive bipartite
graphs", Israel J. Math. 215 (2016). On the even torus `F_L` with
monomer-dimer activity `t`, let `p` be the covered-vertex density,
`q = p/6` the occupancy probability of a given edge, and `a` the
probability that both edges of one opposite pair of a coordinate
plaquette are occupied. Lavi proves:

- (Lemma 2.1, reflection/Cauchy-Schwarz) `a(1 - 2q + a) >= q^2`.
  Hence `a >= a*(q)`, the positive root of `a(1-2q+a) = q^2`,
  `a*(q) = (sqrt((1-2q)^2 + 4q^2) - (1-2q))/2`.
- (Lemma 2.2, Heilmann-Lieb path identity, retaining the four
  plaquette paths) `r >= 4a^2`, where `r = Q - t(1-p)^2` and
  `Q = q(1-q)`.
- (Section 3, entropy-gap identity) with
  `B0 = (1/2) log(3125/1296)` the Schrijver bound and `g(p)` the
  entropy gap over the 6-regular tree benchmark,
  `g'(p) = -(1/2) log(1 - r/Q)`, `g(0) = 0`, and
  `g(1) = L^-3 log PM(F_L) - B0`.

Since `0 <= 4a*(q)^2/Q <= 4a^2/Q <= r/Q < 1` and `-log(1-x)` is
increasing, `g'(p) >= -(1/2) log(1 - 4a*(q)^2/(q(1-q)))` with
`q = p/6`. Integrating over `p in [0,1]` (so `dp = 6 dq`) and
letting `L -> infinity` through even values (Friedland-Peled
identify the periodic and free limits) gives

    ell_3 >= B0 + J,
    J = integral_0^{1/6} -3 log(1 - 4a*(q)^2/(q(1-q))) dq.

Lavi lower-bounds `a*(q)` by a polynomial and `-log(1-x)` by
`x + x^2/2`, obtaining `J > 47/10000`. We keep both exact.

## Certified quadrature

The integrand `f(q) = -3 log(1 - 4a*(q)^2/(q(1-q)))` is increasing
on `(0, 1/6]`. Indeed write `a* = qv`; then `v(1-2q+qv) = q` and
`0 < v < 1` (the joint occupancy `a` is at most the single-edge
occupancy `q`, and `a*(q) <= a`). Differentiating,
`v'(1-2q+2qv) = 1 + 2v - v^2 > 0`, and `1-2q+2qv =
1-2q+2a*(q) > 0` for `q <= 1/6`, so `v` is increasing. Hence
`4a*(q)^2/(q(1-q)) = 4qv^2/(1-q)` is a product of increasing
positive functions, and so is `f`. Also `f(0+) = 0`.

Therefore the left-endpoint Riemann sum over `N = 200000` equal
cells of `[0, 1/6]` is a rigorous lower bound for `J`. `run.py`
evaluates each term at the exact rational left endpoint
`q = i/(6N)` in mpmath interval arithmetic (25 digits), using the
cancellation-free form
`a*(q) = q^2 / ((sqrt((1-2q)^2+4q^2) + (1-2q))/2)`, sums the lower
interval endpoints, adds an interval evaluation of
`B0 = (1/2) log(3125/1296)`, and floors the result to 8 decimal
places. Every rounding is outward (interval) or downward (the
final floor), so the printed lower end is a rigorous lower bound
for `B0 + J <= ell_3`. Numerically `B0 + J = 0.4448449371...`;
the Riemann-sum defect at `N = 200000` is about `5.7e-8`, giving
the printed `0.44484488`. Run time is about 30 seconds, one core.

## Disclosure

During Step 0 duplicate checking, a GitHub search returned the body
of open PR #253727, which reports a lower end of 0.4448446832987
obtained by retaining Lavi's quadratic root with rational cells.
That body was seen; no code was read or copied. The computation
here differs in retaining the full logarithm (not only its
quadratic part) and in using a monotone left-endpoint Riemann sum
evaluated in interval arithmetic, which yields the slightly larger
certified lower end above. Credit for the underlying inequality is
Lavi's (and Csikvari's framework); this is an enclosure, not a
determination of the constant.
