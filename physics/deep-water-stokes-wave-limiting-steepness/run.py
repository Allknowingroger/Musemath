#!/usr/bin/env python3
"""Exact rational check for a crude Stokes steepness enclosure.

Claimed interval [0, 29/100] for s_ext = H/lambda, explicitly
non-progress (the brief asks for width at most 1e-8).

Mathematics (see README.md): the extreme-wave profile is a graph
y = eta(x), symmetric about crest and trough lines, one crest and
one trough per period, so crest-to-trough horizontal distance is
lambda/2.  Plotnikov-Toland proved the surface inclination angle
|theta| of the extreme wave decreases monotonically from crest to
trough with sup |theta| = 30 degrees; hence |eta'(x)| <= tan(30
degrees) = 1/sqrt(3) almost everywhere between crest and trough.
Integrating, H <= lambda/(2 sqrt(3)).  The cited theorem is not
reproved here; this program checks only the exact rational
rounding 1/(2 sqrt(3)) < 29/100, i.e. 1/12 < (29/100)^2.
"""
import json
from fractions import Fraction as F

# (1/(2 sqrt(3)))^2 = 1/12 exactly; compare with (29/100)^2.
assert F(1, 12) < F(29, 100) ** 2
# Cross-multiplied integer form: 10000 < 841*12 = 10092.
assert 10000 < 841 * 12 == 10092
# Width 29/100 is far above the brief's 1e-8 target: non-progress.
assert F(29, 100) > F(1, 10 ** 8)
# Lower end 0 <= H/lambda since H >= 0 and lambda > 0.

print(json.dumps({"interval": ["0", "29/100"]}))
