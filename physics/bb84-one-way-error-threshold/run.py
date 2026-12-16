#!/usr/bin/env python3
"""Exact certified enclosure [11/100, 14645/100000] for p*, the
BB84 one-way error threshold p* = sup{p in [0,1/2] : r(p) > 0}
as defined in the brief (worst case over Bell-diagonal states with
q_X + q_Y = q_Z + q_Y = p; r(q) the one-way secret-key rate).

Lower end 11/100 (hashing / Shor-Preskill argument, spelled out in
README.md): taking V = X^n and U trivial in the brief's definition
of r(q) gives, for every admissible q,
    r(q) >= H(X|E) - H(X|Y) >= 1 - 2h(p),
where h is binary entropy: H(X|Y) = h(p) since Y differs from X
with probability q_X + q_Y = p, and the entropic uncertainty
relation H(X|E) + H(Xbar|B) >= 1 together with
H(Xbar|B) <= h(p) (conjugate-basis error rate q_Z + q_Y = p) gives
H(X|E) >= 1 - h(p).  At p = 11/100, h(p) < 1/2, so r(11/100) > 0
and p* >= 11/100.  The inequality h(11/100) < 1/2 is the exact
integer comparison
    100^100 < 2^50 * 11^11 * 89^89
verified below (100 h(11/100) = 11 log2(100/11) + 89 log2(100/89)).

Upper end 14645/100000: the brief's known bound
p* <= (2 - sqrt(2))/4 (symmetric extendibility, Moroder-Curty-
Lutkenhaus 2006), cited not proved here, rounded up:
(2 - sqrt(2))/4 <= 14645/100000 iff sqrt(2) >= 14142/10000, and
(14142/10000)^2 = 49999041/25000000 < 2, checked exactly below.

Explicitly non-progress: the brief records p* >= 0.129379 in the
refereed literature (and an unreviewed checker-certified
p* >= 0.13011), far above 11/100, and the upper end merely rounds
up the known bound.  Everything below is exact integer arithmetic.
"""
import json
from fractions import Fraction as F

LOWER = F(11, 100)
UPPER = F(14645, 100000)


def check_lower_end():
    # h(11/100) < 1/2  <=>  100^100 < 2^50 * 11^11 * 89^89.
    assert 100**100 < 2**50 * 11**11 * 89**89
    return LOWER


def check_upper_end():
    # (2 - sqrt(2))/4 <= 14645/100000  <=>  sqrt(2) >= 14142/10000,
    # which follows from (14142/10000)^2 < 2 (both sides positive).
    assert F(14142, 10000) ** 2 < 2
    assert 2 - 4 * UPPER == F(14142, 10000)
    return UPPER


def main():
    lower = check_lower_end()
    upper = check_upper_end()
    assert lower < upper
    # Width 0.03645: explicitly non-progress (known lower 0.129379).
    assert upper - lower > F(36, 1000)
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()
