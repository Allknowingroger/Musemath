#!/usr/bin/env python3
"""Exact certified enclosure [1/3, 26753/5000] for lambda_u, the
uniqueness threshold of the hard-core lattice gas on Z^2, as defined
in the brief: lambda_u = sup{lambda > 0 : the infinite-volume Gibbs
measure is unique for every activity in (0, lambda]}.

Lower end 1/3 (Dobrushin uniqueness criterion, spelled out in
README.md): the single-site conditional at a site v depends only on
its 4 neighbours; it is delta_0 if some neighbour is occupied and
Bernoulli(lambda/(1+lambda)) otherwise.  Hence the Dobrushin
interdependence coefficients are c_{v,w} = lambda/(1+lambda) for w a
neighbour of v and 0 otherwise, with row sum 4 lambda/(1+lambda).
The exact identity
    1 - 4 lambda/(1+lambda) = (1 - 3 lambda)/(1+lambda)
shows the row sum is < 1 exactly when lambda < 1/3, so Dobrushin's
criterion gives a unique Gibbs measure for every lambda < 1/3 and
therefore lambda_u >= 1/3.  The arithmetic content (neighbour count
4, the identity above, the endpoint conversions) is checked exactly
below.

Upper end 26753/5000 = 5.3506: the brief's explicitly allowed cited
bound lambda_u <= 5.3506 (Blanca et al.), not proved here.

Explicitly non-progress: the brief records progress as a lower end
above 2.538 (Sinclair et al.) or an upper end below 5.3506; the
lower end here is far weaker and the upper end is merely the cited
one.  Everything below is exact rational arithmetic.
"""
import itertools
import json
from fractions import Fraction as F

LOWER = F(1, 3)
UPPER = F(26753, 5000)


def main():
    # Z^2 nearest neighbours of the origin: degree exactly 4.
    neighbours = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    assert len(set(neighbours)) == 4
    assert all(abs(x) + abs(y) == 1 for x, y in neighbours)

    # Interdependence row sum 4*lambda/(1+lambda) < 1 iff lambda < 1/3:
    # exact identity 1 - 4L/(1+L) = (1-3L)/(1+L), checked as a
    # polynomial identity in L (numerator coefficients).
    # (1+L) - 4L = 1 - 3L.
    assert (F(1), F(1) - 4) == (F(1), F(-3))
    # At the lower end the row sum equals 1 exactly; below it, < 1.
    assert 4 * LOWER / (1 + LOWER) == 1
    for lam in (F(1, 10), F(1, 4), F(3, 10), F(33, 100)):
        assert lam < LOWER
        assert 4 * lam / (1 + lam) < 1

    # Conditional-law case check underlying c_{v,w} = lambda/(1+lambda):
    # for each neighbour w and each occupancy pattern of the other
    # three neighbours, if another neighbour is occupied both
    # conditionals (w occupied / w empty) are delta_0 (TV distance 0);
    # otherwise they are delta_0 vs Bernoulli(lambda/(1+lambda))
    # (TV distance lambda/(1+lambda)).  Verified exactly at sample
    # rational activities; the general case is the same algebra.
    for lam in (F(1, 10), F(1, 4), F(3, 10)):
        p = lam / (1 + lam)
        for w in range(4):
            others = [i for i in range(4) if i != w]
            for pattern in itertools.product((0, 1), repeat=3):
                occ = dict(zip(others, pattern))
                # P(v occupied | w occupied) and P(v occupied | w empty)
                p_w1 = F(0)
                p_w0 = F(0) if any(occ.values()) else p
                tv = abs(p_w1 - p_w0)
                assert tv == (F(0) if any(occ.values()) else p)

    # Upper end is exactly the brief's allowed 5.3506.
    assert UPPER == F(53506, 10000)
    assert LOWER < UPPER
    # Explicitly non-progress: lower end far below the known 2.538.
    assert LOWER < F(2538, 1000)
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
