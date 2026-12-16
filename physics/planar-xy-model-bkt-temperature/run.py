#!/usr/bin/env python3
"""Exact certified enclosure [0, 5673/5000] for T_c, the BKT
temperature of the square-lattice XY model as defined in the brief.

Lower end 0: the brief states Frohlich-Spencer 0 < beta_c < infinity,
so T_c = 1/beta_c is positive, hence >= 0.  The brief explicitly
allows 0 as the lower end.

Upper end 5673/5000 = 1.1346: the brief's allowed Aizenman-Simon
comparison bound, cited not proved here.

Own weaker bound proved in README.md (not needed for the claim):
Dobrushin uniqueness criterion at beta = 1/8.  Changing one neighbour
changes the single-site conditional density by a ratio in
[exp(-4 beta), exp(4 beta)], so each interdependence coefficient is
at most tanh(2 beta) = tanh(1/4) < 1/4, and the row sum over the
4 neighbours is < 1.  Hence correlations decay exponentially at
beta = 1/8, beta_c >= 1/8 and T_c <= 8, far weaker than 1.1346.

Explicitly non-progress: progress means a positive lower end or an
upper end below 1/ln(1+sqrt(2)) ~= 1.13459; neither holds here.
Everything below is exact rational arithmetic.
"""
import json
from fractions import Fraction as F

LOWER = F(0)
UPPER = F(5673, 5000)
BETA = F(1, 8)


def main():
    # Claimed upper end is exactly the brief's allowed 1.1346.
    assert UPPER == F(11346, 10000)
    assert LOWER < UPPER
    # Non-progress at both ends: lower end is 0, and the upper end
    # 1.1346 exceeds the brief's progress bar value 1.13459 (the
    # decimal truncation of 1/ln(1+sqrt(2)) given in the brief).
    assert LOWER == 0
    assert UPPER > F(113459, 100000)
    # Own Dobrushin bound (README.md): coefficient <= tanh(2*BETA)
    # = tanh(1/4) < 1/4 (tanh t < t for t > 0), so the row sum over
    # 4 neighbours is strictly below 4*(1/4) = 1, giving exponential
    # decay at BETA, beta_c >= BETA and T_c <= 1/BETA = 8.
    assert 2 * BETA == F(1, 4)
    assert 4 * F(1, 4) == 1  # strict inequality from tanh(1/4) < 1/4
    assert 1 / BETA == 8
    assert UPPER < 8  # cited end is stronger than the own bound
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
