#!/usr/bin/env python3
"""Certified enclosure for the polyiamond growth constant.

A polyiamond is an edge-connected set of unit triangles of
the triangular tiling, counted up to translation; T(n) is
the number with n cells and lambda_T = lim T(n)^(1/n).
Triangles are encoded (i, j, o): o=0 is the up triangle
with vertices (i,j), (i+1,j), (i,j+1) in the triangular
lattice basis, o=1 the down triangle (i+1,j), (i,j+1),
(i+1,j+1).  Edge-neighbours: Up(i,j) meets Down(i,j),
Down(i-1,j), Down(i,j-1); Down(i,j) meets Up(i,j),
Up(i+1,j), Up(i,j+1).  This is the honeycomb lattice.

Redelmeier enumeration with bitmasks counts every
connected set of up to 14 triangles containing Up(0,0).
A translation class of size n has exactly as many
translates containing Up(0,0) as it has up triangles;
summing over classes, and using the orientation-flipping
symmetry to equate total up and down counts, gives
T(n) = 2 * count_n / n.  The enumeration reproduces the
brief's T(1..8) = 2, 3, 6, 14, 36, 94, 250, 675 and
gives T(14) = 311751 (asserted below).

Bui (2023) proved T is supermultiplicative, so
lambda_T = sup_n T(n)^(1/n) >= T(14)^(1/14).  The exact
rational check (246/100)^14 <= 311751 certifies
lambda_T >= 2.46.  The upper end 3.62 is the brief's
stated refereed allowance (Barequet, Rote and Shalah;
their bound is 1+2z+3z^2 = 3.6107186...), not a new
computation.  No floating-point arithmetic is used.
"""
import json
import sys
from fractions import Fraction

sys.setrecursionlimit(10000)

W = 31          # animals through the origin of size <= 14
OFF = 15        # lie in |i|, |j| <= 13
MAXN = 14
counts = [0] * (MAXN + 1)


def idx(i, j, o):
    return ((j + OFF) * W + (i + OFF)) * 2 + o


def neighbours(i, j, o):
    if o == 0:
        return [(i, j, 1), (i - 1, j, 1), (i, j - 1, 1)]
    return [(i, j, 0), (i + 1, j, 0), (i, j + 1, 0)]


def rec(animal, size, untried, excluded):
    counts[size] += 1
    if size == MAXN:
        return
    while untried:
        c = untried.pop()
        excluded |= 1 << c
        o = c & 1
        t = c // 2
        i = t % W - OFF
        j = t // W - OFF
        new_untried = list(untried)
        for ni, nj, no in neighbours(i, j, o):
            if abs(ni) > 13 or abs(nj) > 13:
                continue
            n = idx(ni, nj, no)
            bit = 1 << n
            if (not animal & bit and not excluded & bit
                    and n not in new_untried):
                new_untried.append(n)
        rec(animal | (1 << c), size + 1, new_untried, excluded)


def main():
    origin = idx(0, 0, 0)
    rec(1 << origin, 1,
        [idx(i, j, o) for i, j, o in neighbours(0, 0, 0)], 0)
    t = [None] + [2 * counts[n] // n for n in range(1, MAXN + 1)]
    assert all(2 * counts[n] % n == 0 for n in range(1, MAXN + 1))
    assert t[1:9] == [2, 3, 6, 14, 36, 94, 250, 675], t[1:9]
    assert t[14] == 311751, t[14]
    assert Fraction(246, 100) ** 14 <= t[14]
    print(json.dumps({"interval": ["2.46", "3.62"]}))


if __name__ == "__main__":
    main()
