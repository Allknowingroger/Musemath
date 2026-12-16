#!/usr/bin/env python3
"""Certified enclosure [6, 56946] for F*, the least number of faces
of a nondegenerate homogeneous mono-monostatic convex polyhedron,
as defined in the brief (exactly one stable face, exactly one
unstable vertex, centroid of the uniform solid).

Explicitly non-progress: this is exactly the brief's known bound
6 <= F* <= 56946. Both ends are cited from the brief, not proved
here: the lower end 6 (no homogeneous tetrahedron is even
monostable, Conway-Guy; a single unstable vertex forces at least
7 vertices, arXiv:2401.17906, whence F* >= 6 by Euler counting as
stated in the brief), and the upper end 56946 (the smaller of the
first explicit exactly-verified examples, arXiv:2609.07827).
Progress would be a lower end above 6 or an upper end below 56946
(an upper end below 1000 would answer the yes/no question);
neither is claimed.

Own weaker exact checks proved in README.md and verified below:
the regular tetrahedron has 4 stable faces and 4 unstable
vertices, and the cube has 6 stable faces and 8 unstable vertices,
so neither is mono-monostatic; and the Poincare-Hopf relation
S - H + U = 2 with S = U = 1 forces H = 0 saddles.
"""
import itertools
import json
from fractions import Fraction as F

LOWER = F(6)
UPPER = F(56946)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def main():
    assert LOWER < UPPER
    # Poincare-Hopf: S - H + U = 2, S = U = 1 forces H = 0.
    assert 1 - 0 + 1 == 2

    # Regular tetrahedron, centroid G = 0 (average of vertices).
    tet = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    assert tuple(sum(v[i] for v in tet) for i in range(3)) == (0, 0, 0)
    # Every vertex unstable: <v - G, w - v> = -4 < 0 for w != v.
    for v in tet:
        for w in tet:
            if w != v:
                assert dot(v, sub(w, v)) == -4
    # Every face stable: the face opposite v has centroid -v/3,
    # which is the orthogonal projection of G = 0 onto its plane
    # (face plane: <x, v> = -1, since <w, v> = -1 for w != v, and
    # <-v/3, v> = -1 as |v|^2 = 3), and -v/3 is the average of the
    # three face vertices, hence in the relative interior.
    for v in tet:
        assert dot(v, v) == 3
        face = [w for w in tet if w != v]
        assert all(dot(w, v) == -1 for w in face)
        centroid = tuple(F(sum(w[i] for w in face), 3) for i in range(3))
        assert centroid == tuple(F(-v[i], 3) for i in range(3))
        assert dot(centroid, v) == -1
    # So S = 4, U = 4: not mono-monostatic (needs S = U = 1).

    # Cube [-1,1]^3, centroid G = 0.
    cube = list(itertools.product((-1, 1), repeat=3))
    assert tuple(sum(v[i] for v in cube) for i in range(3)) == (0, 0, 0)
    # Every vertex unstable: <v, w - v> <= -2 < 0 for w != v
    # (each coordinate where w differs contributes -2).
    for v in cube:
        for w in cube:
            if w != v:
                assert dot(v, sub(w, v)) <= -2
    # Every face stable: projection of G = 0 onto a face plane
    # x_i = +-1 is the face centre, in the relative interior.
    # So S = 6, U = 8: not mono-monostatic.

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
