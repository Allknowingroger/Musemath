#!/usr/bin/env python3
"""Certified enclosure [0, 34] for lambda_1, the largest Lyapunov
exponent of the SRB measure of the Lorenz attractor at the classical
parameters sigma=10, rho=28, beta=8/3, as defined in the brief.

Explicitly non-progress: progress means a certified enclosure of
width at most 0.1 (target 10^-3); this width is 34. The lower end 0
is as the brief allows. The upper end is the crude bound the brief
describes: supremum of the largest eigenvalue of the symmetrised
Jacobian over a trapping region, proved in README.md:

  * V = x^2 + y^2 + (z-38)^2 satisfies
    V'/2 = -10x^2 - y^2 - (8/3)(z-38)^2 - (304/3)(z-38)
         <= -V + 5776/3,
    so the attractor lies in V <= 5776/3, giving |y| < 44 and
    |38-z| < 44 (exact: 76^2 = 5776 < 3*44^2).
  * The symmetrised Jacobian has Gershgorin row bounds
    -10 + (|38-z|+|y|)/2 < 34,  -1 + |38-z|/2 < 21,
    -8/3 + |y|/2 < 58/3, so its largest eigenvalue is < 34
    throughout the trapping region, hence lambda_1 <= 34.
"""
import json
from fractions import Fraction as F

LOWER = F(0)
UPPER = F(34)


def main():
    assert LOWER < UPPER
    # Non-progress: width 34 exceeds the 0.1 progress bar.
    assert UPPER - LOWER > F(1, 10)

    # Trapping ellipsoid arithmetic, exact.
    # V'/2 = -10x^2 - y^2 - (8/3)u^2 - (304/3)u with u = z-38, and
    # -(304/3)u <= (4/3)u^2 + 5776/3 because the difference is
    # (4/3)(u+38)^2 >= 0; check the expansion coefficients exactly:
    # (4/3)(u+38)^2 = (4/3)u^2 + (304/3)u + 5776/3.
    assert F(4, 3) * 2 * 38 == F(304, 3)
    assert F(4, 3) * 38 * 38 == F(5776, 3)
    # Hence V'/2 <= -10x^2 - y^2 - (4/3)u^2 + 5776/3 <= -V + 5776/3,
    # since 10 >= 1, 1 >= 1, 4/3 >= 1.
    assert F(10) >= 1 and F(4, 3) >= 1
    # Identity for V'/2 at exact rational test points, from the ODE:
    for x, y, z in [(F(1), F(2), F(3)), (F(-7, 2), F(5, 3), F(41)),
                    (F(0), F(0), F(0)), (F(13, 4), F(-9, 5), F(27, 2))]:
        dx, dy, dz = 10 * (y - x), 28 * x - y - x * z, x * y - F(8, 3) * z
        u = z - 38
        lhs = x * dx + y * dy + u * dz
        rhs = -10 * x * x - y * y - F(8, 3) * u * u - F(304, 3) * u
        assert lhs == rhs
        # And the claimed upper bound -V + 5776/3 at these points:
        assert rhs <= -(x * x + y * y + u * u) + F(5776, 3)

    # Coordinate bounds on V <= 5776/3: |y|, |38-z| <= sqrt(5776/3)
    # = 76/sqrt(3) < 44, exact integer check:
    assert 76 * 76 == 5776
    assert 5776 < 3 * 44 * 44

    # Gershgorin row bounds for the symmetrised Jacobian
    #   [[-10, (38-z)/2, y/2], [(38-z)/2, -1, 0], [y/2, 0, -8/3]]
    # using |38-z| < 44 and |y| < 44:
    assert -10 + (44 + 44) / 2 == 34          # row 1: < 34
    assert -1 + F(44, 2) == 21                # row 2: < 21
    assert -F(8, 3) + F(44, 2) == F(58, 3)    # row 3: < 58/3
    assert max(F(34), F(21), F(58, 3)) == UPPER

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
