"""Certified lower bound for polycube-growth-constant-cubic-lattice-animals.

Overlap concatenation (Barequet, Ben-Shachar and Osegueda, EuroCG 2020,
method [O1]): for fixed polycubes counted up to translation,
A_3(m)^2 <= A_3(2m-1) for every m >= 1 (proof in README.md).
Iterating, A_3(m)^(2^k) <= A_3(2^k (m-1) + 1), and taking
(2^k (m-1) + 1)-th roots and k -> infinity gives
lambda_3 >= A_3(m)^(1/(m-1)).

With the cited count A_3(22) = 306405169166373418 (P. Thompson 2024,
via OEIS A001931; see README for provenance and for the fallback using
the refereed A_3(19) count), exact integer arithmetic below verifies
(68026/10000)^21 < A_3(22), hence lambda_3 > 6.8026.
The upper end 9.3835 is the refereed Barequet-Shalah bound allowed by
the problem statement.  Prints {"interval": ["6.8026", "9.3835"]}.
"""
import json
from fractions import Fraction

A22 = 306405169166373418   # cited count, OEIS A001931 (Thompson 2024)
A19 = 651459315795897      # refereed count (Luther-Mertens), fallback
LO = Fraction(68026, 10000)
LO_FALLBACK = Fraction(66526, 10000)
HI = Fraction(93835, 10000)

assert LO ** 21 < A22, "lower-bound certificate failed"
assert LO_FALLBACK ** 18 < A19, "fallback certificate failed"
assert LO < HI
print(json.dumps({"interval": ["6.8026", "9.3835"]}))
