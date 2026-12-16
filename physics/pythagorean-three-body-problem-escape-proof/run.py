"""Exact rational checks of the Pythagorean three-body initial data.

The quantity is chi in {0, 1}: chi = 1 exactly when the orbit is
collision-free for all t >= 0, body 1 escapes to infinity from the
centre of mass of bodies 2 and 3, and |q2 - q3| stays bounded.
By definition 0 <= chi <= 1, which is also the brief's known
interval.  This script does NOT prove or disprove the escape; it
only verifies, in exact rational arithmetic, the initial-data
invariants stated in the brief.  Explicitly non-progress.
"""
from fractions import Fraction
from math import isqrt

m = [Fraction(3), Fraction(4), Fraction(5)]
q = [(Fraction(1), Fraction(3)),
     (Fraction(-2), Fraction(-1)),
     (Fraction(1), Fraction(-1))]
v = [(Fraction(0), Fraction(0))] * 3

# Centre of mass at the origin.
com = tuple(sum(m[i] * q[i][k] for i in range(3)) / sum(m)
            for k in range(2))
assert com == (Fraction(0), Fraction(0)), com

# Angular momentum zero (initial velocities vanish).
ang = sum(m[i] * (q[i][0] * v[i][1] - q[i][1] * v[i][0])
          for i in range(3))
assert ang == 0

# Pairwise distances: |q1-q2| = 5, |q1-q3| = 4, |q2-q3| = 3.
def dist(i, j):
    d2 = sum((q[i][k] - q[j][k]) ** 2 for k in range(2))
    r = isqrt(d2.numerator // d2.denominator)
    assert Fraction(r * r) == d2, (i, j, d2)
    return Fraction(r)

assert (dist(0, 1), dist(0, 2), dist(1, 2)) == (5, 4, 3)

# Energy: kinetic 0, potential -sum m_i m_j / |q_i - q_j|.
kinetic = sum(m[i] * sum(v[i][k] ** 2 for k in range(2))
              for i in range(3)) / 2
potential = -sum(m[i] * m[j] / dist(i, j)
                 for i in range(3) for j in range(i + 1, 3))
energy = kinetic + potential
assert kinetic == 0
assert energy == Fraction(-769, 60), energy

# Moment of inertia I = sum m_i |q_i|^2 = 60, and by the
# Lagrange-Jacobi identity I'' = 4T + 2U_pot (U_pot the signed
# potential energy), so I''(0) = 2 * (-769/60) = -769/30 < 0:
# the configuration initially contracts.  No escape conclusion.
inertia = sum(m[i] * sum(q[i][k] ** 2 for k in range(2))
              for i in range(3))
assert inertia == 60, inertia
assert 4 * kinetic + 2 * potential == Fraction(-769, 30)

# chi in {0, 1} by definition, hence the certified interval.
import json
print(json.dumps({"interval": ["0", "1"]}))
