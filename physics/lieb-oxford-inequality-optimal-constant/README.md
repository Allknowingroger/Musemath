# Lieb-Oxford optimal constant — certified enclosure [767/1000, 79/50]

Quantity: `C_LO`, the smallest constant for which
`E_ind(P) >= -C * int rho_P^(4/3)` holds for every `N >= 2` and every
symmetric probability measure `P` on `(R^3)^N`, as defined in the brief.

## Result (explicitly non-progress)

`767/1000 <= C_LO <= 79/50`, i.e. `[0.767, 1.58]`. Progress in the
brief means a lower end above `1.4442` or an upper end below
`1.5338543774`; neither bar is approached. The upper end is the
brief's known refereed bound, cited; the lower end is proved here by
an explicit trial measure and is far weaker than the known `1.4442`.

## Lower end: an N = 2 uniform-ball trial

Take `N = 2` and `P` the product of two copies of the uniform
distribution on the unit ball in `R^3` (density `f = 3/(4 pi)` inside
the ball). `P` is symmetric, and its one-body density is
`rho(x) = 2 f(x) = 3/(2 pi)` for `|x| < 1`, `0` outside; in
particular `rho` is in `L^1 cap L^(4/3)`, so `P` is admissible.

Write `X, Y` for independent uniform points in the unit ball. Then

- `E_P[1/|x_1 - x_2|] = E[1/|X - Y|]`.
- `(1/2) int int rho(x) rho(y)/|x-y| dx dy
   = (1/2) * 4 * E[1/|X - Y|] = 2 E[1/|X - Y|]`,

so `E_ind(P) = -E[1/|X - Y|]`.

The Newtonian potential of the uniform unit ball (total mass 1) at
radius `r <= 1` is `Phi(r) = 3/2 - r^2/2` (shell theorem / direct
integration). Hence, using `E|X|^2 = 3/5` for the uniform unit ball,

`E[1/|X - Y|] = E[Phi(|X|)] = 3/2 - (1/2)(3/5) = 6/5`,

so `E_ind(P) = -6/5` exactly.

Also

`int rho^(4/3) = (3/(2 pi))^(4/3) * (4 pi/3) = 2 * (3/(2 pi))^(1/3)`.

Every admissible constant `C` must satisfy
`-6/5 = E_ind(P) >= -C * int rho^(4/3)`, i.e.

`C >= (6/5) / (2 * (3/(2 pi))^(1/3)) = (3/5) * (2 pi/3)^(1/3)`,

and the cube of the right-hand side is `18 pi/125`. Using the
standard bound `pi > 31415/10000`, `run.py` verifies by exact rational
arithmetic that `(767/1000)^3 < (18/125) * (31415/10000) < 18 pi/125`;
cubing is strictly increasing on positive reals, so
`C_LO >= 767/1000`.

## Upper end

`79/50 = 1.58` is the brief's known refereed upper bound (Lewin, Lieb
and Seiringer 2022), which the brief explicitly allows as an end of a
one-sided claim. It is cited, not proved here.

## Error analysis

There is no numerical error to analyse: the trial-measure integrals
above are exact closed forms, the only inequality used is
`pi > 31415/10000`, and `run.py` checks the resulting rational
comparison `(767/1000)^3 < (18/125)(31415/10000)` in exact
`Fraction` arithmetic, then prints the interval. The upper end is a
cited theorem from the brief, not a computation.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for physics
carries no open-PR count, so crowding is unverified.
