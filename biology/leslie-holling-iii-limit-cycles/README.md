# Two limit cycles via an exact Bautin point — certified non-progress

**Claim: [2, 2] certified limit cycles. This is explicitly non-progress:**
the record is 4 cycles (2 stable); this certifies 2 cycles, one of them
stable, for some rational parameters near the Bautin point below. It does
not approach the 5-cycle or 3-stable-cycle targets.

## Method (exact focal values + Bautin cyclicity, per the brief's contract)

Take `r = K = h = 1`, `a = 98`, `b = 0`, `m = 126`, `s = 1/7`. Then
`x0 = y0 = 1/7` is a positive equilibrium and the Jacobian there is
`[[1/7, -6/7], [1/7, -1/7]]`: trace 0, determinant `5/49`, so it is a
weak focus candidate with `w = sqrt(5)/7`. In coordinates
`(dx, dy) = P(u, v)`, `P = [[-6/7, 0], [-1/7, -sqrt(5)/7]]`, the linear
part is `[[0, -w], [w, 0]]`.

`run.py` works in exact arithmetic in `Q(sqrt(5))` (no floating point):
it builds the Taylor jets of the transformed vector field through degree
5 by exact series operations, and verifies that the Lyapunov function
`V = (u^2+v^2)/2 + V3 + V4 + V5 + V6` with the coefficients listed in the
program satisfies, degree by degree through degree 6,

```
Vdot = 0*(u^2+v^2)^2 - (1168/35)*(u^2+v^2)^3 + O(|(u,v)|^7).
```

So the first focal value is exactly 0 and the second is exactly
`-1168/35 != 0`: a weak focus of order exactly 2. (The coefficients of
`V` were derived by solving the homological equations; the program
re-verifies the resulting identities exactly, so the certificate does not
depend on how they were found.)

Unfolding transversality: along `b = 0`, equilibrium fixed at `x0 = 1/7`
by `m = (6/7)(a/49 + 1)*49`, and on the Hopf curve `s = fx(a)`, symbolic
elimination (derivative tensors substituted into the standard first
Lyapunov coefficient formula, numerator factored) gives the first focal
value as a positive multiple of `-G(a)` with
`G(a) = (80/823543)a^3 + (16/2401)a^2 - (544/343)a` for `a` near 98
(the positive factor is `x0 (x0-1)^4 (a x0^2+1)^4 fx (a x0^2+1)` divided
by a positive denominator, with `x0 = 1/7`, `fx > 0`). `run.py` verifies
`G(98) = 0`, `G'(98) = 864/343 != 0`, `G(97) < 0 < G(99)`. Also
`alpha = (fx(a) - s)/2` has `d alpha/ds = -1/2`. Hence
`(a, s) -> (l1, alpha)` is a local diffeomorphism at the Bautin point,
and parameters with `alpha < 0 < l1` exist arbitrarily close to it —
rational ones included, by density. For such parameters the Bautin
normal form `r' = alpha r + l1 r^3 + l2 r^5 + O(r^7)` with `l2 < 0` has
two small positive roots, giving two limit cycles around `(1/7, 1/7)`,
hence inside `x > 0, y > 0` when the perturbation is small; the inner
cycle is unstable and the outer is stable. This is exactly the
"exact focal-value computation at a weak focus with a Bautin-type
cyclicity argument" route named in the verification contract.

Honest limitations: the perturbed rational parameters are proved to
exist but are not named explicitly, and no validated Poincare return map
is enclosed. As numerical corroboration only (not part of the
certificate), at `a = 90, b = 0, m = 834/7, s = 0.1102` a floating-point
return-map scan on the section `y = 1/7` shows displacement signs
`-, +, -` (about `-1.8e-5`, `+3.3e-4`, `-3.4e-4`), consistent with two
cycles. Validated return-map attempts (interval/affine/Taylor-model
integration over the long period) suffered radius blow-up and were
abandoned; no rigor is claimed for them.

## Error analysis

There is no numerical error: every assertion in `run.py` is an exact
identity in `Q(sqrt(5))` or `Q`. The only non-computational step is the
Bautin cyclicity theorem applied as above, with transversality verified
exactly. Runtime is well under a second; no network.
