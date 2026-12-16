#!/usr/bin/env python3
"""Exact certified enclosure [4000/4671, 1] for phi_T, supremum of
upper densities of packings of R^3 by congruent regular tetrahedra.

Lower end 4000/4671 is brief's explicitly allowed cited end
(Chen, Engel and Glotzer 2010), not proved here. Upper end 1 is
trivial: disjoint interiors, so volume fraction in any large region
is at most 1, hence upper density and its supremum are <= 1.

Own weaker enclosure [1/3, 1] proved in README: tetrahedron with
vertices (0,0,0),(1,1,0),(1,0,1),(0,1,1) is regular (all squared
edge lengths 2, checked exactly), lies in unit cube, volume
|det|/6 = 2/6 = 1/3; its Z^3 translates have disjoint interiors
(distinct unit cubes), giving density 1/3.

Explicitly non-progress: progress means upper end <= 0.99 (for
example) or lower end above 4000/4671; neither holds. Best proved
upper bound in brief is 1 - 2.6e-25, far stronger than 1.
"""
import json, itertools
from fractions import Fraction as F
LOWER=F(4000,4671); UPPER=F(1)
V=[(0,0,0),(1,1,0),(1,0,1),(0,1,1)]
def main():
    assert LOWER<UPPER
    # non-progress bars
    assert not (UPPER<=F(99,100))
    assert not (LOWER>F(4000,4671))
    # regular: all squared edge lengths =2; in unit cube
    for a,b in itertools.combinations(V,2):
        assert sum((x-y)**2 for x,y in zip(a,b))==2
    assert all(0<=c<=1 for v in V for c in v)
    # determinant of edge vectors from V0
    a,b,c=[tuple(V[i][j]-V[0][j] for j in range(3)) for i in (1,2,3)]
    det=(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
         +a[2]*(b[0]*c[1]-b[1]*c[0]))
    assert abs(det)==2
    assert F(abs(det),6)==F(1,3)
    assert F(1,3)<LOWER  # own bound weaker than cited
    print(json.dumps({"interval":[str(LOWER),str(UPPER)]}))
if __name__=="__main__":
    main()
