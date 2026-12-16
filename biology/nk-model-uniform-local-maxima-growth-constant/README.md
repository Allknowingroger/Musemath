# NK model, uniform K=1: certified enclosure of lambda_1 (not claimed as progress)

**Not claimed as new progress.** This certifies an enclosure of width
`3/1000000000` for the uniform `K=1` constant `lambda_1` only — the
brief's warm-up quantity. It does not meet the brief's warm-up target
(width `<= 10^-12` or a closed form), and it says nothing about the
main targets (the `K=2` uniform and Gaussian `K=1` constants). The
problem is crowded: 10 open PRs (#22, #29, #127, #178, #216, #226,
#276, #341, #356, #422) already exist, which may contain this or far
tighter enclosures. Duplicate-disclosed; handoff/review bodies were
not read or used, no upstream code was read or copied, and no
Builds-on is claimed.

## Claim semantics

`claim.json` is
`{"interval": ["571667752/1000000000", "571667755/1000000000"]}`:
a certified enclosure `0.571667752 <= lambda_1 <= 0.571667755` for
the uniform `K=1` constant. It is not an interval for either main
target constant.

Per the brief (Durrett–Limic), `lambda_1` is the largest eigenvalue
of the integral operator on `L^2[0,1]`,

```
(Tg)(x) = int_0^1 F2(x+y) g(y) dy,
F2(s) = s^2/2            (0 <= s <= 1),
F2(s) = 1 - (2-s)^2/2    (1 <= s <= 2),
```

`T` is self-adjoint (symmetric kernel) and `F2 >= 0`.

## Certificate

Take the explicit degree-8 polynomial `h` with coefficients
`[2453521210, 6804547519, 5649005325, -5831205313, 656558429,
324972863, -34147881, -24258242, 1006091] / 10^10`
(found by a floating-point Galerkin computation in scratch work;
only the exact checks in `run.py` are claimed). For polynomial `h`,
`Th` is again a polynomial: splitting the integral at `y = 1-x` and
expanding in monomials gives it exactly, and `run.py` checks the
result against direct piecewise integration in `y` at nine rational
points `x`. All arithmetic is exact rational.

- *Lower bound.* The Rayleigh quotient
  `<h,Th>/<h,h> = 1968943762788314331632294091773/3444209950242813409117345840920
  = 0.5716677529049894... > 0.571667752` exactly. Since `T` is
  self-adjoint with largest eigenvalue `lambda_1`, every Rayleigh
  quotient is `<= lambda_1`, so `lambda_1 > 0.571667752`.
- *Upper bound (Collatz–Wielandt).* `run.py` verifies `h > 0` and
  `HI*h - Th > 0` on all of `[0,1]`, where `HI = 0.571667755`, by
  exact Bernstein coefficients with adaptive subdivision (Bernstein
  basis polynomials are nonnegative on each subinterval, so
  all-positive coefficients imply positivity there; `h` needs no
  subdivision, `HI*h - Th` needs depth 3). Then `lambda_1 <= HI`:
  for a real eigenfunction `g` with `Tg = lambda_1 g`, put
  `w = |g|`, continuous and nonzero. Since `F2 >= 0`,
  `Tw >= |Tg| = lambda_1 w` pointwise, so
  `lambda_1 int w h <= int (Tw) h = int w (Th) <= HI int w h`
  (symmetry of the kernel), and `int w h > 0` since `h > 0`.

Hence `0.571667752 <= lambda_1 <= 0.571667755`, width `3e-9`: inside
the published rigorous interval `[0.571455, 0.609273]` quoted in the
brief, but wider than the brief's `1e-12` warm-up target and not
claimed as progress over the open work disclosed above.

`run.py` is standard-library only, exact rational arithmetic
throughout, and runs in well under a second.
