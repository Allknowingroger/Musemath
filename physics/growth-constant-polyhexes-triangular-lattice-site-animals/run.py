#!/usr/bin/env python3
"""Certified enclosure for the polyhex growth constant lambda_H.

Own exact enumeration (Redelmeier's algorithm) of the fixed
polyhexes with up to 11 cells, i.e. connected 11-site subsets
of the triangular lattice up to translation.  Animals
containing the origin are enumerated; each translation class
of size n has exactly n translates containing the origin, so
H(n) = (animals of size n containing the origin) / n.

Klarner concatenation gives H(m) H(n) <= H(m+n), hence
lambda_H = sup_n H(n)^(1/n) >= H(11)^(1/11).  The exact
rational check below verifies 3.68^11 <= H(11), so
lambda_H >= 3.68.  The upper end 5.91 is the brief's stated
refereed allowance (Voege and Guttmann 2003).
"""
import json
import sys
from fractions import Fraction

sys.setrecursionlimit(10000)

W = 21
OFF = 10
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]


def idx(x, y):
    return (y + OFF) * W + (x + OFF)


NB = [0] * (W * W)
for yy in range(-OFF, OFF + 1):
    for xx in range(-OFF, OFF + 1):
        mask = 0
        for dx, dy in DIRS:
            if abs(xx + dx) <= OFF and abs(yy + dy) <= OFF:
                mask |= 1 << idx(xx + dx, yy + dy)
        NB[idx(xx, yy)] = mask

COUNTS = [0] * 12


def rec(size, animal, untried, excluded):
    COUNTS[size] += 1
    if size == 11:
        return
    u = untried
    while u:
        lsb = u & -u
        u -= lsb
        cell = lsb.bit_length() - 1
        new_untried = (untried | NB[cell]) & ~animal & ~excluded & ~lsb
        rec(size + 1, animal | lsb, new_untried, excluded)
        excluded |= lsb
        untried &= ~lsb


def main():
    origin = idx(0, 0)
    rec(1, 1 << origin, NB[origin], 0)
    # H(n) for n = 1..11; the first eight values are the
    # brief's stated sequence, used here as a sanity check.
    h = []
    for n in range(1, 12):
        assert COUNTS[n] % n == 0
        h.append(COUNTS[n] // n)
    assert h[:8] == [1, 3, 11, 44, 186, 814, 3652, 16689], h
    assert h[10] == 1716033, h
    # Exact rational lower-end check: 3.68^11 <= H(11).
    assert Fraction(368, 100) ** 11 <= h[10]
    print(json.dumps({"interval": ["3.68", "5.91"]}))


if __name__ == "__main__":
    main()
