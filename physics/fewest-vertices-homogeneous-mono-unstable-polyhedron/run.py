#!/usr/bin/env python3
"""Certified enclosure [7, 18] for V_U, the fewest vertices of a
homogeneous (uniform density) mono-unstable convex polyhedron:
exactly one unstable equilibrium, i.e. exactly one vertex v with
(w - v).(v - G) < 0 for every adjacent vertex w, G the centre of mass.

Both ends are the brief's known bounds, cited not proved here, and
the claim is explicitly non-progress (progress would be a lower end
above 7 or an upper end below 18):
  lower 7:  Bozoki, Domokos, Papp and Regos (2024), as stated in
            the brief.
  upper 18: mono-unstable homogeneous polyhedra with 18 vertices
            (and 18 faces) have been constructed, as stated in the
            brief.

Own exact checks (weaker than the cited ends):
  * The identity (w-v).(v-G) = (|w-G|^2 - |v-G|^2 - |w-v|^2)/2,
    checked exactly on rational examples. Hence every vertex at
    maximal distance from G is unstable: for adjacent w,
    |w-G| <= |v-G| and |w-v| > 0, so the dot product is negative.
    In particular every such polyhedron has at least one unstable
    equilibrium, and two vertices tied for farthest are both
    unstable.
  * Regular tetrahedron (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1):
    centroid G = 0 (average of the vertices), every pair adjacent,
    (w-v).v = w.v - |v|^2 = -1 - 3 = -4 < 0, so all 4 vertices are
    unstable; it is not mono-unstable.
  * Cube (+-1,+-1,+-1): G = 0 by symmetry, adjacent vertices differ
    in one coordinate, (w-v).v = 1 - 3 = -2 < 0, so all 8 vertices
    are unstable; it is not mono-unstable.
These do not improve either cited end.
"""
import itertools
import json
from fractions import Fraction as F

LOWER = F(7)
UPPER = F(18)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def unstable_count(vertices, adjacent, G):
    count = 0
    for i, v in enumerate(vertices):
        if all(dot(sub(vertices[j], v), sub(v, G)) < 0
               for j in adjacent[i]):
            count += 1
    return count


def main():
    assert LOWER < UPPER
    # Non-progress: neither end improves on the brief's known bounds.
    assert not (LOWER > 7)
    assert not (UPPER < 18)

    # The key identity, on exact rational examples.
    examples = [
        ((F(1), F(2), F(3)), (F(-1), F(0), F(2)), (F(1, 3), F(-1, 2), F(0))),
        ((F(0), F(0), F(0)), (F(2), F(-1), F(1)), (F(1, 4), F(1, 4), F(-3, 4))),
    ]
    for v, w, G in examples:
        lhs = dot(sub(w, v), sub(v, G))
        rhs = (dot(sub(w, G), sub(w, G)) - dot(sub(v, G), sub(v, G))
               - dot(sub(w, v), sub(w, v))) / 2
        assert lhs == rhs

    # Regular tetrahedron: all 4 vertices unstable.
    tet = [(F(1), F(1), F(1)), (F(1), F(-1), F(-1)),
           (F(-1), F(1), F(-1)), (F(-1), F(-1), F(1))]
    # All squared edge lengths equal (regular), centroid at origin.
    edges = {dot(sub(a, b), sub(a, b))
             for a, b in itertools.combinations(tet, 2)}
    assert edges == {F(8)}
    assert tuple(sum(v[k] for v in tet) / 4 for k in range(3)) == (F(0),) * 3
    tet_adj = [[j for j in range(4) if j != i] for i in range(4)]
    for i, v in enumerate(tet):
        for j in tet_adj[i]:
            assert dot(sub(tet[j], v), v) == F(-4)
    assert unstable_count(tet, tet_adj, (F(0), F(0), F(0))) == 4

    # Cube: all 8 vertices unstable.
    cube = [(F(x), F(y), F(z)) for x in (1, -1) for y in (1, -1)
            for z in (1, -1)]
    assert tuple(sum(v[k] for v in cube) / 8 for k in range(3)) == (F(0),) * 3
    cube_adj = [[j for j, w in enumerate(cube)
                 if sum(1 for k in range(3) if w[k] != v[k]) == 1]
                for v in cube]
    assert all(len(a) == 3 for a in cube_adj)
    for i, v in enumerate(cube):
        for j in cube_adj[i]:
            assert dot(sub(cube[j], v), v) == F(-2)
    assert unstable_count(cube, cube_adj, (F(0), F(0), F(0))) == 8

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
