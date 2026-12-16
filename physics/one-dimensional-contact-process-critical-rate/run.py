#!/usr/bin/env python3
"""Exact certified enclosure [1/2, 971/500] for lambda_c, the
critical infection rate of the one-dimensional nearest-neighbour
contact process with recovery rate 1 (each infected site infects
each neighbour at rate lambda), as defined in the brief.

Lower end 1/2 (infection-path counting, spelled out in README.md):
in the graphical construction, if the process started from {0} is
nonempty at time t there is an infection path from (0,0) to some
(x,t).  For a fixed sequence of k jumps the expected number of
realisations (jump times with arrows present and no recovery mark
on the occupied site-time segments, of total length t) is
lambda^k e^{-t} t^k/k!, and there are 2^k direction sequences, so
    P(A_t nonempty) <= e^{-t} sum_k (2 lambda t)^k/k!
                      = e^{(2 lambda - 1) t}.
For every lambda < 1/2 this tends to 0, so the survival
probability rho(lambda) = 0 and lambda_c >= 1/2.  The only
arithmetic content is 2*(1/2) = 1, checked exactly below.

Upper end 971/500 = 1.942: the brief's explicitly allowed cited
bound lambda_c <= 1.942 (Liggett 1995), not proved here.

Explicitly non-progress: the brief records the refereed enclosure
1.5517 <= lambda_c <= 1.942 (lower end Sudbury 2001); the lower
end here is far weaker and the upper end is merely the cited one.
Everything below is exact rational arithmetic.
"""
import json
from fractions import Fraction as F

LOWER = F(1, 2)
UPPER = F(971, 500)


def main():
    # Path-counting exponent 2*lambda - 1 < 0 for lambda < LOWER.
    assert 2 * LOWER == 1
    # Upper end is exactly the brief's allowed 1.942.
    assert UPPER == F(1942, 1000)
    assert LOWER < UPPER
    # Width 1.442: explicitly non-progress (known lower 1.5517).
    assert UPPER - LOWER > F(144, 100)
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
