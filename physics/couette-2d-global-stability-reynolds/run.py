#!/usr/bin/env python3
"""Certified enclosure [0, 1/19] for kappa(L) = 1/Re_G(L) at
L = 1659/1000, the reciprocal global-stability Reynolds number of
two-dimensional plane Couette flow (full-gap/full-velocity-difference
units, Re = 1/nu), as defined in the brief.

Explicitly non-progress: progress would be an upper end below
1/R_* with R_* approx 197.639, or a positive lower end. Neither
holds here; 1/19 is far weaker than 1/197.639 and the lower end
is 0 (allowed by the brief; kappa >= 0 by definition, with
kappa = 0 iff Re_G = +infinity).

Upper end, elementary energy method (proved in README.md):
for a perturbation u, E = (1/2)||u||^2 satisfies
  dE/dt = -int u1 u2 - (1/Re)||grad u||^2
        <= (1/2 - pi^2/Re)||u||^2,
using |int u1 u2| <= (1/2)||u||^2 (Cauchy-Schwarz / AM-GM) and
Poincare in y on the width-1 interval with Dirichlet ends,
||d_y u||^2 >= pi^2 ||u||^2. Hence exponential decay of E for
every Re < 2 pi^2, so Re_G >= 2 pi^2 and kappa <= 1/(2 pi^2).
Exact rational check below: pi > 31415/10000 gives
2 pi^2 > 19, i.e. 1/(2 pi^2) < 1/19, so kappa <= 1/19.
This is exactly the brief's explicitly allowed elementary bound.
"""
import json
from fractions import Fraction as F

LOWER = F(0)
UPPER = F(1, 19)


def main():
    assert LOWER < UPPER
    # Non-progress: lower end not positive; upper end 1/19 is not
    # below 1/197.639 (checked exactly against 197639/1000).
    assert not (LOWER > 0)
    assert not (UPPER < F(1000, 197639))

    # pi > 31415/10000 (standard bound), hence 2 pi^2 > 19 exactly:
    pi_lo = F(31415, 10000)
    assert 2 * pi_lo * pi_lo > 19
    # Equivalently the energy threshold 2 pi^2 exceeds 19, so
    # kappa <= 1/(2 pi^2) < 1/19 = UPPER.
    assert F(1, 1) / (2 * pi_lo * pi_lo) < UPPER

    # Energy-method coefficient check: dE/dt <= (1/2 - pi^2/Re)||u||^2
    # is negative iff Re < 2 pi^2. At Re = 19 the coefficient bound
    # (1/2 - pi_lo^2/19) is already negative, exactly:
    assert F(1, 2) - pi_lo * pi_lo / 19 < 0
    # AM-GM step used for |u1 u2| <= (u1^2+u2^2)/2, exact identity:
    for a, b in [(F(3, 7), F(-5, 11)), (F(2), F(2)), (F(0), F(9, 4))]:
        assert (a * a + b * b) / 2 - abs(a * b) == (abs(a) - abs(b)) ** 2 / 2
        assert abs(a * b) <= (a * a + b * b) / 2

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
