"""Certified enclosure for E_8^*, the LJ8 global minimum energy.

V(x) = 4 * sum_{i<j} (r_ij^-12 - r_ij^-6), reduced units, 8 atoms.

Lower end (own exact argument): each pair term is 4(t^2 - t) with
t = r_ij^-6 > 0, and 4(t^2 - t) + 1 = (2t - 1)^2 >= 0, so every pair
contributes at least -1.  There are C(8,2) = 28 pairs, hence
E_8^* >= -28 for every configuration.

Upper end (own computation): the explicit configuration below
(coordinates found by numerical optimisation in scratch, then rounded
to 6 decimal places) has its energy enclosed exactly: coordinates are
parsed as exact rationals and the energy is summed in exact Fraction
arithmetic.  The exact energy is <= -19.821489, so E_8^* <= -19.821489.

Honest caveat: explicitly NOT progress.  The brief's progress bar is a
certified lower end above -19.8215; the pair bound -28 is far below it.
The upper end merely reproduces the putative minimum -19.821489
(Cambridge Cluster Database, as cited in the brief) as an exactly
enclosed energy of an explicit configuration.
"""
from fractions import Fraction
import json

COORDS = [
    ("-0.434780", "-0.724260", "0.554016"),
    ("-0.968290", "0.260271", "0.439362"),
    ("-0.492369", "-0.226294", "-0.442708"),
    ("0.454450", "-0.720397", "-0.130395"),
    ("0.478710", "0.270031", "-0.663641"),
    ("-0.395558", "0.876999", "-0.308102"),
    ("0.143156", "0.213028", "0.402182"),
    ("1.214680", "0.050622", "0.149286"),
]


def main():
    # Pair bound: 4(t^2 - t) >= -1 for all t, checked as (2t-1)^2 >= 0
    # on a rational grid as a sanity check of the algebra.
    for num in range(0, 2001):
        t = Fraction(num, 1000)
        assert 4 * (t * t - t) + 1 == (2 * t - 1) ** 2 >= 0
    pairs = 8 * 7 // 2
    assert pairs == 28
    lo = Fraction(-pairs)

    pts = [[Fraction(s) for s in row] for row in COORDS]
    assert len({tuple(p) for p in pts}) == 8  # distinct points
    energy = Fraction(0)
    for i in range(8):
        for j in range(i + 1, 8):
            r2 = sum((pts[i][k] - pts[j][k]) ** 2 for k in range(3))
            assert r2 > 0
            energy += 4 * (r2 ** -6 - r2 ** -3)
    hi = Fraction(-19821489, 1000000)
    assert energy <= hi, float(energy)
    assert lo <= energy
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
