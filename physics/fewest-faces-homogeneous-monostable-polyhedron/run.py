#!/usr/bin/env python3
"""Exact checks for fewest-faces homogeneous monostable polyhedron.

Claimed interval [5, 14] is the brief's known bound, cited not
proved here: Conway-Guy no homogeneous tetrahedron monostable
(F_min >= 5); Reshetov 14-face example (F_min <= 14).
Own weaker exact checks below: regular tetrahedron S=4 stable
faces, cube S=6, neither monostable.  Centroid G=0 in both;
projection of G onto a face plane is checked to be the face
centroid/centre, in the relative interior.
"""
import json
from fractions import Fraction as F
from itertools import combinations

# Regular tetrahedron vertices, centroid 0.
tet = [(F(1), F(1), F(1)), (F(1), F(-1), F(-1)),
       (F(-1), F(1), F(-1)), (F(-1), F(-1), F(1))]
assert tuple(sum(v[i] for v in tet) for i in range(3)) == (0, 0, 0)
# All squared edge lengths 8.
for a, b in combinations(tet, 2):
    assert sum((a[i] - b[i]) ** 2 for i in range(3)) == 8
stable_tet = 0
for opp in tet:  # face opposite opp: plane opp.x = -1
    face = [v for v in tet if v != opp]
    for v in face:
        assert sum(opp[i] * v[i] for i in range(3)) == -1
    # Projection of G=0 onto plane opp.x=-1 is -opp/3,
    # which equals the face centroid: relative interior.
    cent = tuple(sum(v[i] for v in face) / 3 for i in range(3))
    assert cent == tuple(-opp[i] / 3 for i in range(3))
    stable_tet += 1
assert stable_tet == 4  # not monostable

# Cube [-1,1]^3, centroid 0: 6 faces x_i = +/-1, projection
# of G is face centre, relative interior.
stable_cube = 0
for i in range(3):
    for s in (F(1), F(-1)):
        centre = tuple(s if j == i else F(0) for j in range(3))
        assert centre[i] == s
        assert all(abs(centre[j]) < 1 for j in range(3) if j != i)
        stable_cube += 1
assert stable_cube == 6  # not monostable

print(json.dumps({"interval": ["5", "14"]}))
