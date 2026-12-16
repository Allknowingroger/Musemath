#!/usr/bin/env python3
"""Certified enclosure [0, 1/29] for theta = 1/p*, where p* is the
least period of an attracting periodic orbit of the classical Henon
map H(x,y) = (1 + y - (7/5)x^2, (3/10)x) in Henon's quadrilateral Q
(theta = 0 if none), as defined in the brief.

Explicitly non-progress: the brief's known bound is already
0 <= theta <= 1/29 (Galias and Tucker 2015: all periodic orbits of
period <= 28 at the classical parameters have been found rigorously
and none is a sink). The lower end 0 is by definition; the upper end
1/29 is that cited known bound, not proved here. Progress would be
a positive lower end (a sink exists) or an upper end 1/(N+1) with
N >= 29 (no sink of period <= N in Q).

Own weaker exact check proved in README.md: there is no period-1
sink anywhere in R^2. A fixed point has y = (3/10)x and
x = 1 + (3/10)x - (7/5)x^2, i.e. (7/5)x^2 + (7/10)x - 1 = 0, so
x = (-7/10 +- sqrt(609/100)) / (14/5). Since 246/100 < sqrt(609/100)
< 247/100 (exact squares below), both fixed points have |x| > 62/100.
DH(x,y) = [[-(14/5)x, 1], [3/10, 0]] has trace -(14/5)x and
determinant -3/10; by the Jury criteria both eigenvalues lie inside
the unit disc only if |trace| < 1 + determinant = 7/10, i.e.
|x| < 1/4. Contradiction, so neither fixed point is attracting.
This only excludes period 1, far short of period 28.
"""
import json
from fractions import Fraction as F

LOWER = F(0)
UPPER = F(1, 29)


def main():
    assert LOWER < UPPER

    # Discriminant of (7/5)x^2 + (7/10)x - 1 = 0, exact.
    a, b, c = F(7, 5), F(7, 10), F(-1)
    disc = b * b - 4 * a * c
    assert disc == F(609, 100)
    # sqrt(disc) bounds, exact rational squares.
    assert F(246, 100) ** 2 < disc < F(247, 100) ** 2
    # Fixed-point x coordinates (-b +- sqrt(disc)) / (2a): the larger
    # exceeds (-7/10 + 246/100)/(14/5) and the smaller is below
    # (-7/10 - 246/100)/(14/5); both have |x| > 62/100.
    x_hi_min = (-F(7, 10) + F(246, 100)) / (2 * a)
    x_lo_max = (-F(7, 10) - F(246, 100)) / (2 * a)
    assert x_hi_min > F(62, 100)
    assert x_lo_max < -F(62, 100)
    # Jury sink condition |trace| < 1 + det would need |x| < 1/4.
    det = F(-3, 10)
    assert 1 + det == F(7, 10)
    assert F(7, 10) / F(14, 5) == F(1, 4)
    assert F(62, 100) > F(1, 4)
    # Fixed-point equation identity at exact rational test points:
    # y = (3/10)x and x = 1 + y - (7/5)x^2 iff (7/5)x^2+(7/10)x-1 = 0.
    for x in [F(0), F(1), F(-3, 2), F(5, 7)]:
        y = F(3, 10) * x
        assert (1 + y - F(7, 5) * x * x) - x == -(a * x * x + b * x + c)

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
