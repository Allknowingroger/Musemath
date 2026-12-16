#!/usr/bin/env python3
"""Exact certified enclosure [3/2, 201/100] for the diamond-lattice
ice configuration constant w = lim E(D_n)^{1/N_n}, where E(D_n) is
the number of Eulerian orientations (in-degree = out-degree = 2 at
every vertex) of a periodic diamond-lattice box with N_n vertices.

Lower end 3/2: the brief's quantity field explicitly allows 3/2
below (Pauling's bound) for a one-sided claim; cited, not proved
here.

Upper end 201/100 (own counting argument; full details in
README.md): the diamond lattice is bipartite with parts A, B of
n = N/2 vertices each and is 4-regular.  In an Eulerian orientation
the edges oriented A -> B form a spanning 2-regular subgraph S, and
S determines the orientation (complement oriented B -> A), so
orientations are in bijection with spanning 2-regular subgraphs.
Each such S is a disjoint union of even cycles, hence decomposes
into an ordered pair (M1, M2) of disjoint perfect matchings with
M1 union M2 = S; different S give disjoint sets of pairs, so
E <= #{ordered pairs of disjoint perfect matchings}.
By Bregman's bound on the permanent of a 0-1 matrix with row sums
d (at most (d!^{1/d})^n perfect matchings in a d-regular bipartite
graph with parts of size n): the number of choices for M1 is at
most (4!^{1/4})^n = 24^{n/4}, and for each M1 the remaining graph
is 3-regular, so the number of choices for M2 is at most
(3!^{1/3})^n = 6^{n/3}.  Hence E <= 24^{n/4} 6^{n/3} and, with
N = 2n,
    w <= 24^{1/8} 6^{1/6} < 201/100,
the last inequality being the exact integer comparison
(201/100)^24 > 24^3 * 6^4 verified below.

Explicitly non-progress: the brief's progress bars are a lower end
above 1.5053744189 or an upper end below 1.52769873835; this
interval [1.5, 2.01] meets neither.  Everything below is exact
rational/integer arithmetic, plus a finite enumeration on K_{4,4}
illustrating the counting step (orientations = 2-regular spanning
subgraphs <= ordered disjoint perfect-matching pairs).
"""
import itertools
import json
from fractions import Fraction as F

LOWER = F(3, 2)
UPPER = F(201, 100)


def check_upper_end():
    # w <= 24^{1/8} 6^{1/6} < 201/100, i.e. raising to the 24th
    # power, 24^3 * 6^4 < (201/100)^24.  Exact integer comparison.
    assert 24**3 * 6**4 * 100**24 < 201**24
    return UPPER


def check_counting_on_k44():
    # Finite illustration of the counting argument on the 4-regular
    # bipartite graph K_{4,4} (parts of size n = 4): perfect
    # matchings are permutations; an Eulerian orientation corresponds
    # to a spanning 2-regular subgraph S (edges oriented A -> B);
    # each S is the union of an ordered pair of disjoint perfect
    # matchings, and distinct S give disjoint sets of pairs, so
    # #orientations <= #ordered disjoint pairs.  Bregman's bound
    # would give #pairs <= 24^{4/4} * 6^{4/3}, checked exactly as
    # #pairs^3 <= 24^3 * 6^4.
    perms = list(itertools.permutations(range(4)))
    pairs = 0
    subgraphs = set()
    for a in perms:
        for b in perms:
            if all(a[i] != b[i] for i in range(4)):
                pairs += 1
                subgraphs.add(frozenset(
                    [(i, a[i]) for i in range(4)]
                    + [(i, b[i]) for i in range(4)]))
    orientations = len(subgraphs)
    assert len(perms) == 24
    assert orientations <= pairs
    assert pairs**3 <= 24**3 * 6**4
    # Each S really is 2-regular: every A-vertex and B-vertex has
    # degree exactly 2 in S (checked for every enumerated S).
    for s in subgraphs:
        for i in range(4):
            assert sum(1 for (x, y) in s if x == i) == 2
            assert sum(1 for (x, y) in s if y == i) == 2
    return orientations, pairs


def main():
    upper = check_upper_end()
    check_counting_on_k44()
    assert LOWER < upper
    # Width 0.51: explicitly non-progress against both brief bars.
    assert upper - LOWER > F(1, 2)
    print(json.dumps({"interval": [str(LOWER), str(upper)]}))


if __name__ == "__main__":
    main()
