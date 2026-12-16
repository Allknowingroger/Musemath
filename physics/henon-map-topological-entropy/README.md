# Henon map topological entropy — certified enclosure [46469/100000, 1733/2500]

Quantity: `h = h_top(H|_K)` for the Henon map
`H(x, y) = (1 + y - (7/5) x^2, (3/10) x)` on its set `K` of points
with bounded full orbit, per iteration, natural logarithm, as
defined in the brief.

## Result (explicitly non-progress)

`46469/100000 <= h <= 1733/2500`, i.e. `[0.46469, 0.6932]`.
Progress in the brief means a validated upper bound below `log 2`
(no nontrivial rigorous upper bound is known) or a lower bound
above `0.46469`; neither holds here. Both ends are the brief's
explicitly allowed cited ends; the only bound proved here is the
far weaker `h <= 2 ln(21/5)` below.

## Ends of the claimed interval

- Lower end `46469/100000 = 0.46469`: the brief's allowed known
  lower bound (Newhouse et al. 2008). Cited, not proved here.
- Upper end `1733/2500 = 0.6932`: the brief's allowed known upper
  bound, `log 2` rounded up. Cited, not proved here.

## Own weaker bound: h <= 2 ln(21/5)

This is an elementary Lipschitz/separated-set bound, much weaker
than the cited `0.6932`; it is not what the claim rests on.

**Step 1: K lies in a rectangle.** Let `(x_n, y_n) = H^n(z)` for
`z in K`. Since `y_{n+1} = (3/10) x_n`, we have `y_n = (3/10)
x_{n-1}` and

`x_{n+1} = 1 + (3/10) x_{n-1} - (7/5) x_n^2` for every integer `n`.

The orbit is bounded, so `M = sup_n |x_n|` is finite. Rearranging,

`(7/5) x_n^2 = 1 + (3/10) x_{n-1} - x_{n+1} <= 1 + (13/10) M`

for every `n`; taking the supremum over `n` gives
`(7/5) M^2 <= 1 + (13/10) M`, i.e. `14 M^2 - 13 M - 10 =
(7M - 10)(2M + 1) <= 0`. Since `M >= 0`, `M <= 10/7`. Also
`|y_n| = (3/10) |x_{n-1}| <= 3/7`. Hence

`K` is contained in the rectangle
`R = [-10/7, 10/7] x [-3/7, 3/7]`,

which is convex and contains every iterate of every point of `K`.

**Step 2: H is (21/5)-Lipschitz on R.** The derivative is
`DH(x, y) = [[-(14/5) x, 1], [3/10, 0]]`. For `|x| <= 10/7`,
`|(14/5) x| <= 4`, so the squared Frobenius norm of `DH` is at
most `16 + 1 + 9/100 = 1709/100 < 441/25 = (21/5)^2`. The operator
norm is at most the Frobenius norm, so `||DH|| <= 21/5` on `R`,
and by the mean value inequality on the convex set `R`, `H` is
`L`-Lipschitz on `R` for `L = 21/5`, in the Euclidean metric.
Consequently, for `z, w in K` and every `k >= 0`,
`d(H^k z, H^k w) <= L^k d(z, w)`, since all iterates stay in `K`,
hence in `R`.

**Step 3: separated-set count.** Use Bowen's definition: for
`n >= 1` and `eps > 0`, let `s(n, eps)` be the largest cardinality
of a subset of `K` that is `eps`-separated in the Bowen metric
`d_n(z, w) = max_{0 <= k < n} d(H^k z, H^k w)`; then
`h = lim_{eps -> 0} limsup_n (1/n) log s(n, eps)`.

If `d(z, w) < eps / L^n` then `d(H^k z, H^k w) <= L^k d(z, w) <
eps` for all `k < n` (as `L > 1`), so `z, w` cannot both lie in an
`(n, eps)`-separated set. Cover `R` by a grid of squares of side
`eps / (2 L^n)`; each square has diameter
`eps / (sqrt(2) L^n) < eps / L^n`, so each contains at most one
point of a separated set. The number of squares needed is at most
`(20 L^n / (7 eps) + 1) (6 L^n / (7 eps) + 1) = O_eps(L^{2n})`.
Hence `s(n, eps) <= C(eps) L^{2n}` and

`h <= 2 log L = 2 ln(21/5) ~= 2.87`,

far weaker than the cited `0.6932`. `run.py` checks the exact
rational arithmetic: the factorisation
`(7M - 10)(2M + 1) = 14 M^2 - 13 M - 10`, the equality case at
`M = 10/7`, `|y| <= 3/7`, and `1709/100 < (21/5)^2`.

## Error analysis

There is no numerical error to analyse: the claimed ends are exact
rationals (`46469/100000 = 0.46469` and `1733/2500 = 0.6932`) taken
from the brief's allowed cited bounds, and the own bound uses only
the analytic steps above plus exact rational arithmetic in
`run.py`, which then prints the interval.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified.
