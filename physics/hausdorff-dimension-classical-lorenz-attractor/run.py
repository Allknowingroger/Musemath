#!/usr/bin/env python3
"""Certified enclosure [2, 12007/5000] for d = dim_H Lambda, the
Hausdorff dimension of the classical Lorenz attractor (sigma=10,
rho=28, beta=8/3), as defined in the brief.

Explicitly non-progress: this is exactly the brief's known bound
2 <= d <= 2.4014. The lower end 2 is cited from the brief (d > 2 by
Moreira-Pacifico-Romana for geometric Lorenz attractors, Tucker for
the classical case; no explicit margin). The upper end is Leonov's
Lyapunov-dimension bound, cited from the brief, not proved here:
d <= 3 - 2(sigma+1+beta)/(sigma+1+sqrt((sigma-1)^2+4 sigma rho))
   = 3 - (82/3)/(11+sqrt(1201)) = 2.40131...
This script verifies exactly, in rational arithmetic, that that
expression is <= 12007/5000 = 2.4014. Progress would be an explicit
lower bound 2+eps or an upper bound below 2.4013; neither claimed.

Own weaker checks proved in README.md: 1 <= d <= 3. Upper: Lambda is
a subset of R^3, so dim_H Lambda <= 3. Lower: Lambda is the closure
of the unstable manifold of the origin, a nonconstant smooth curve
through the origin (unstable eigenvalue checked exactly below), so
it contains a smooth arc and dim_H Lambda >= 1.
"""
import json
from fractions import Fraction as F

LOWER = F(2)
UPPER = F(12007, 5000)


def main():
    assert LOWER < UPPER

    sigma, rho, beta = F(10), F(28), F(8, 3)
    # Leonov expression: 3 - 2(sigma+1+beta)/(sigma+1+sqrt((sigma-1)^2+4 sigma rho))
    assert 2 * (sigma + 1 + beta) == F(82, 3)
    assert sigma + 1 == 11
    assert (sigma - 1) ** 2 + 4 * sigma * rho == 1201
    # Show 3 - (82/3)/(11+sqrt(1201)) <= 12007/5000, i.e.
    # (82/3)/(11+sqrt(1201)) >= 3 - 12007/5000 = 2993/5000, i.e.
    # 82*5000 >= 3*2993*(11+sqrt(1201)) = 8979*(11+sqrt(1201)),
    # i.e. sqrt(1201) <= 410000/8979 - 11. Both sides positive; square.
    assert 3 - UPPER == F(2993, 5000)
    rhs = F(82 * 5000, 3 * 2993) - 11
    assert rhs > 0
    assert rhs * rhs >= 1201
    # Also the expression exceeds 2.4013 (so this rounding does not
    # accidentally claim progress below the 2.4013 bar):
    # 3 - (82/3)/(11+sqrt(1201)) > 24013/10000 iff
    # sqrt(1201) > 820000/(3*5987) - 11, checked by squaring.
    rhs2 = F(820000, 3 * 5987) - 11
    assert rhs2 > 0
    assert rhs2 * rhs2 < 1201

    # Own weaker lower check: Jacobian at origin has eigenvalues
    # -beta and roots of lam^2 + (sigma+1) lam + sigma(1-rho) = 0;
    # discriminant (sigma+1)^2 - 4 sigma (1-rho) = 1201 > 121 = 11^2,
    # so the larger root (-11+sqrt(1201))/2 > 0: a genuine unstable
    # direction, unstable manifold a nonconstant smooth curve.
    assert (sigma + 1) ** 2 - 4 * sigma * (1 - rho) == 1201
    assert 1201 > 11 ** 2

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
