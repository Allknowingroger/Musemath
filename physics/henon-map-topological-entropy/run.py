#!/usr/bin/env python3
"""Exact certified enclosure [46469/100000, 1733/2500] for h, the
topological entropy of the Henon map H(x,y) = (1 + y - (7/5)x^2,
(3/10)x) on its set K of bounded orbits, as defined in the brief.

Both ends are the brief's explicitly allowed cited ends, not proved
here: lower 0.46469 (Newhouse et al. 2008) and upper 0.6932
(log 2 rounded up).

Own weaker upper bound proved in README.md (not needed for the
claim): h <= 2 ln(21/5).  Sketch: for a bounded orbit write
x_{n+1} = 1 + (3/10) x_{n-1} - (7/5) x_n^2 and M = sup |x_n|.
Then (7/5) x_n^2 = 1 + (3/10) x_{n-1} - x_{n+1} <= 1 + (13/10) M
for every n, so (7/5) M^2 <= 1 + (13/10) M, i.e.
14 M^2 - 13 M - 10 = (7M - 10)(2M + 1) <= 0, hence M <= 10/7 and
K lies in the rectangle [-10/7, 10/7] x [-3/7, 3/7].  On that
rectangle the Frobenius norm of DH is at most 21/5 (checked exactly
below), so H is (21/5)-Lipschitz there, and a grid/separated-set
count gives h <= 2 ln(21/5) (README.md).

Explicitly non-progress: progress means a lower bound above
0.46469 or an upper bound below log 2; neither holds here (the
upper end 0.6932 is log 2 rounded up, per the brief).
Everything below is exact rational arithmetic.
"""
import json
from fractions import Fraction as F

LOWER = F(46469, 100000)
UPPER = F(1733, 2500)
A = F(7, 5)
B = F(3, 10)
M_BOUND = F(10, 7)
LIP = F(21, 5)


def main():
    # Claimed ends are exactly the brief's allowed decimals.
    assert LOWER == F(46469, 100000)
    assert UPPER == F(6932, 10000)
    assert LOWER < UPPER
    # Non-progress: lower end equals (does not exceed) the brief's
    # 0.46469 bar; upper end is the brief's rounded-up log 2.
    assert LOWER == F(46469, 100000)
    # Orbit bound algebra: a*M^2 <= 1 + (1+|b|)*M with a = 7/5,
    # |b| = 3/10 is 14 M^2 - 13 M - 10 <= 0 after clearing
    # denominators, and 14 M^2 - 13 M - 10 = (7M - 10)(2M + 1),
    # whose nonnegative root is M = 10/7.
    assert 1 + abs(B) == F(13, 10)
    # (7M-10)(2M+1) = 14 M^2 - 13 M - 10, checked at three points
    # (a quadratic identity follows).
    for m in (F(0), F(1), F(3, 2)):
        assert (7 * m - 10) * (2 * m + 1) == 14 * m * m - 13 * m - 10
    # Equality case: a*M^2 = 1 + (13/10)*M at M = 10/7.
    assert A * M_BOUND ** 2 == 1 + F(13, 10) * M_BOUND
    # y-coordinate bound: |y| = |b| * |x_{-1}| <= (3/10)(10/7) = 3/7.
    assert abs(B) * M_BOUND == F(3, 7)
    # Lipschitz bound: DH = [[-2a x, 1], [b, 0]] with |x| <= 10/7,
    # so |2a x| <= 4 and the squared Frobenius norm is at most
    # 16 + 1 + (3/10)^2 = 1709/100 < (21/5)^2 = 441/25.
    assert 2 * A * M_BOUND == 4
    frob_sq = 16 + 1 + B ** 2
    assert frob_sq == F(1709, 100)
    assert frob_sq < LIP ** 2
    # The own bound 2 ln(21/5) is far weaker than the cited upper
    # end: 21/5 > 2 and ln 2 > 1/2 (since e < 4), so
    # 2 ln(21/5) > 2 ln 2 > 1 > UPPER.
    assert LIP > 2
    assert UPPER < 1
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
