"""Certified enclosure for oriented bond percolation on Z^2.

Lower end (own computation): there are exactly 2^n directed paths of
length n from the origin (each step right or up; enumerated below for
n <= 20 as a check of the count).  Hence, by a union bound over those
paths, P(origin reaches level n) <= 2^n p^n.  For p < 1/2 this tends
to 0, so theta(p) = 0 and p_c >= 1/2.  The endpoint check
2 * (1/2) = 1 is exact rational arithmetic.

Upper end: the brief's stated allowance p_c <= 2/3 (Liggett 1995, as
cited in the brief), not a new computation.
"""
from fractions import Fraction
import json


def count_paths(n):
    # Dynamic programming over endpoints (x, n - x): paths to (x, y)
    # come from (x - 1, y) and (x, y - 1).
    row = [1]
    for _ in range(n):
        row = [1] + [row[i - 1] + row[i] for i in range(1, len(row))] + [1]
    return sum(row)


def main():
    for n in range(21):
        assert count_paths(n) == 2 ** n
    lo = Fraction(1, 2)
    assert 2 * lo == 1  # 2^n p^n -> 0 for every p < lo
    hi = Fraction(2, 3)  # brief allowance (Liggett 1995)
    assert lo < hi
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
