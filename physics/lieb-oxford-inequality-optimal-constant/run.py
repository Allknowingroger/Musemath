#!/usr/bin/env python3
"""Exact certified enclosure [767/1000, 79/50] for C_LO, the optimal
constant in the Lieb-Oxford inequality as defined in the brief.

Lower end 767/1000 (explicit trial measure, spelled out in README.md):
take N = 2 and P the product of two copies of the uniform distribution
on the unit ball, so the one-body density is rho = 3/(2 pi) on the unit
ball and 0 outside.  With X, Y independent uniform in the unit ball,
E_ind(P) = E[1/|X-Y|] - (1/2) * 4 * E[1/|X-Y|] = -E[1/|X-Y|] = -6/5,
and int rho^(4/3) = 2 * (3/(2 pi))^(1/3).  Hence every admissible C
satisfies C >= (6/5) / (2 * (3/(2 pi))^(1/3)) = (3/5) * (2 pi/3)^(1/3),
whose cube is 18 pi/125.  The exact integer comparison below, using
pi > 31415/10000, shows (767/1000)^3 < 18 pi/125, so C_LO >= 767/1000.

Upper end 79/50 = 1.58: the brief's known refereed bound
(Lewin, Lieb and Seiringer 2022), cited not proved here; the brief
explicitly allows 1.58 as the upper end.

Explicitly non-progress: progress means a lower end above 1.4442 or an
upper end below 1.5338543774; neither bar is approached.  Everything
below is exact rational arithmetic.
"""
import json
from fractions import Fraction as F

LOWER = F(767, 1000)
UPPER = F(79, 50)


def main():
    # Trial-measure constants (derived in README.md):
    #   -E_ind(P) = 6/5,  int rho^(4/3) = 2*(3/(2 pi))^(1/3),
    #   ratio = (3/5)*(2 pi/3)^(1/3),  ratio^3 = 18 pi/125.
    assert F(3, 5) ** 3 * F(2, 3) == F(18, 125)
    # pi > 31415/10000 (standard bound), so ratio^3 > 18/125*31415/10000
    # and the claimed lower end cubes to strictly less than that.
    assert LOWER ** 3 < F(18, 125) * F(31415, 10000)
    # Hence ratio > 767/1000 (cubing is strictly increasing on positives)
    # and C_LO >= 767/1000.
    # Upper end is exactly the brief's allowed 1.58.
    assert UPPER == F(158, 100)
    assert LOWER < UPPER
    # Explicitly non-progress at both ends.
    assert LOWER < F(14442, 10000)
    assert UPPER > F(15338543774, 10000000000)
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
