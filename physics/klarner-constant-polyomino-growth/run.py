#!/usr/bin/env python3
"""Certified enclosure for Klarner's constant (polyomino growth).

Enumerates, by Redelmeier's algorithm with bitmasks, every
edge-connected set of up to 12 cells of Z^2 containing the
origin.  Each translation class of size n has exactly n
translates containing the origin, so A(n) = count_n / n.
The enumeration reproduces the brief's sequence
A(1..7) = 1, 2, 6, 19, 63, 216, 760 and gives
A(12) = 505861 (asserted below).

Concatenation gives A(m) A(n) <= A(m+n), so
lambda = sup_n A(n)^(1/n) >= A(12)^(1/12).  The exact
rational check (298/100)^12 <= 505861 certifies
lambda >= 2.98.  The upper end 4.53 is the brief's stated
refereed allowance (Barequet and Shalah 2022), not a new
computation.  No floating-point arithmetic is used.
"""
import json
import sys
from fractions import Fraction

sys.setrecursionlimit(10000)

W = 25          # grid width; animals through the origin of
OFF = 12        # size <= 12 lie in |x|, |y| <= 11
MAXN = 12
counts = [0] * (MAXN + 1)


def idx(x, y):
    return (y + OFF) * W + (x + OFF)


def rec(animal, size, untried, excluded):
    counts[size] += 1
    if size == MAXN:
        return
    while untried:
        c = untried.pop()
        excluded |= 1 << c
        new_untried = list(untried)
        x = c % W - OFF
        y = c // W - OFF
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            if abs(nx) > 11 or abs(ny) > 11:
                continue
            n = idx(nx, ny)
            bit = 1 << n
            if (not animal & bit and not excluded & bit
                    and n not in new_untried):
                new_untried.append(n)
        rec(animal | (1 << c), size + 1, new_untried, excluded)


def main():
    origin = idx(0, 0)
    rec(1 << origin, 1,
        [idx(1, 0), idx(-1, 0), idx(0, 1), idx(0, -1)], 0)
    a = [None] + [counts[n] // n for n in range(1, MAXN + 1)]
    assert all(counts[n] % n == 0 for n in range(1, MAXN + 1))
    assert a[1:8] == [1, 2, 6, 19, 63, 216, 760], a[1:8]
    assert a[12] == 505861, a[12]
    assert Fraction(298, 100) ** 12 <= a[12]
    print(json.dumps({"interval": ["2.98", "4.53"]}))


if __name__ == "__main__":
    main()
