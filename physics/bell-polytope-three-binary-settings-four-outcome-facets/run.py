#!/usr/bin/env python3
"""Certified enclosure [159, C(512,39)] for N, the number of
classes of facets of the (3,3,4,2) bipartite Bell local polytope
under relabelling of each party's settings and of the outcomes of
each setting separately, as defined in the brief.

Explicitly non-progress. The lower end 159 is cited from the
brief (Jesus and Zambrini Cruzeiro list 159 classes and write
that the list may be complete but that they cannot prove it);
it is not proved or re-enumerated here. Progress would be
determining N exactly, in particular proving the 159 listed
classes are all of them or finding a missing class; neither
is claimed. The upper end is an own crude counting bound,
far weaker than any complete enumeration.

Own bound proved in README.md and verified below: the polytope
is the convex hull of the 512 deterministic behaviours and has
affine dimension 39 (exact rational rank computation below).
Every facet therefore contains 39 affinely independent
deterministic vertices, and a facet is determined by any such
39-subset (its affine hull is the facet's affine hull, which
cuts the polytope in that facet). Hence the number of facets,
and a fortiori the number N of facet classes, is at most the
number C(512,39) of 39-subsets of the deterministic vertices.

Own weaker check: the positivity inequality p(a,b|x,y) >= 0
defines a facet (exact rank computation below for one
representative; all choices of (x,y,a,b) form a single class
under the stated relabellings), so N >= 1 by own work alone.
"""
import itertools
import json
from fractions import Fraction as F
from math import comb

LOWER = F(159)
UPPER = F(comb(512, 39))


def deterministic_vertices():
    """All 4^3 * 2^3 = 512 deterministic behaviours.

    Coordinates are p(a,b|x,y) flattened in (x,y,a,b) order,
    x,y in {0,1,2}, a in {0,1,2,3}, b in {0,1}; the behaviour
    for f: settings->Alice outcomes, g: settings->Bob outcomes
    has p(a,b|x,y) = [a=f(x)] [b=g(y)].
    """
    verts = []
    for f in itertools.product(range(4), repeat=3):
        for g in itertools.product(range(2), repeat=3):
            v = [0] * 72
            for x in range(3):
                for y in range(3):
                    v[((x * 3 + y) * 4 + f[x]) * 2 + g[y]] = 1
            verts.append(tuple(v))
    return verts


def affine_dimension(points):
    """Exact affine dimension via rational Gaussian elimination
    on the differences from the first point."""
    rows = [[F(p[j] - points[0][j]) for j in range(72)]
            for p in points[1:]]
    rank = 0
    for c in range(72):
        piv = next((i for i in range(rank, len(rows))
                    if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][c]
        rows[rank] = [x / pv for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [x - fac * y
                           for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def main():
    assert LOWER < UPPER
    verts = deterministic_vertices()
    assert len(verts) == 512
    assert len(set(verts)) == 512
    # Affine dimension of the local polytope is exactly 39.
    assert affine_dimension(verts) == 39
    # Upper bound: each facet contains 39 affinely independent
    # deterministic vertices and is determined by such a subset,
    # so #facets <= C(512,39), and N <= #facets.
    assert UPPER == 50936507213646227557682273214960065107352853347634373824000
    # Positivity face p(a=0,b=0|x=0,y=0) = 0: coordinate index 0.
    # Its deterministic vertices have affine dimension 38, one
    # less than the polytope, so it is a facet; some vertex has
    # the coordinate equal to 1, so the face is proper.
    face = [v for v in verts if v[0] == 0]
    assert any(v[0] == 1 for v in verts)
    assert affine_dimension(face) == 38
    # Hence at least one facet class (positivity) by own work;
    # the claimed lower end 159 is the brief's cited list.
    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
