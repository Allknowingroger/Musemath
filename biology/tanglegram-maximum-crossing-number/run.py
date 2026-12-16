#!/usr/bin/env python3
"""Exact crossing number of an explicit size-16 tanglegram.

L is the balanced binary tree on leaves 0..15 in natural order.
R is the balanced binary tree whose leaf sequence (left to right in
the unflipped layout) is R_LEAVES below.  The matching joins leaf i
of L to leaf i of R.

Claim: crt(T) = 47, hence gamma(16) >= 47, three more than the
published construction value 44 recorded in the brief.

Exact computation.  A layout is a choice of child order at every
internal vertex.  Fix a layout of L, giving a leaf order.  For a
pair of matching edges {a, b}, whether they cross depends only on
the flip at the lowest common ancestor v of a and b in R: if a, b
lie in different child subtrees A, B of v, then with A drawn before
B the pair crosses iff a comes after b in the L order.  Hence, for
this L layout, the optimal R layout contributes, independently at
each internal vertex v of R,

    min(x_v, |A|*|B| - x_v),
    x_v = #{(a, b) in A x B : a before b in the L order},

and crt(T) is the minimum of the sum of these contributions over
all 2^15 layouts of L (the root flip only reverses the order and
does not change the sum).  All arithmetic is exact integer
arithmetic; the program enumerates every L layout.

As a sanity check the same routine is applied to the bit-reversal
tanglegram at n = 8 and n = 16, reproducing the brief's
construction values 8 and 44.
"""
import json


def balanced(leaves):
    leaves = list(leaves)
    if len(leaves) == 1:
        return leaves[0]
    m = len(leaves) // 2
    return (balanced(leaves[:m]), balanced(leaves[m:]))


def leafset(t):
    if isinstance(t, int):
        return [t]
    return leafset(t[0]) + leafset(t[1])


def layouts(t):
    """All leaf orders obtainable by flipping children."""
    if isinstance(t, int):
        return [[t]]
    left = layouts(t[0])
    right = layouts(t[1])
    return [a + b for a in left for b in right] + \
           [b + a for a in left for b in right]


def r_nodes(t):
    if isinstance(t, int):
        return []
    return [(leafset(t[0]), leafset(t[1]))] + r_nodes(t[0]) + r_nodes(t[1])


def crt(L, R, n):
    nodes = r_nodes(R)
    best = None
    for order in layouts(L):
        pos = [0] * n
        for i, x in enumerate(order):
            pos[x] = i
        total = 0
        for A, B in nodes:
            x = sum(1 for a in A for b in B if pos[a] < pos[b])
            total += min(x, len(A) * len(B) - x)
        if best is None or total < best:
            best = total
    return best


def bitrev_perm(n):
    k = n.bit_length() - 1
    assert 1 << k == n
    return [int(format(i, "0%db" % k)[::-1], 2) for i in range(n)]


# The submitted tanglegram: L balanced on 0..15, R balanced with
# this leaf sequence, matching i <-> i.
R_LEAVES = [0, 14, 4, 8, 6, 10, 2, 12, 9, 1, 5, 13, 3, 11, 15, 7]


def main():
    # Sanity checks against the brief's construction values.
    for n, expected in ((8, 8), (16, 44)):
        value = crt(balanced(range(n)), balanced(bitrev_perm(n)), n)
        assert value == expected, (n, value, expected)
    n = 16
    L = balanced(range(n))
    R = balanced(R_LEAVES)
    assert sorted(leafset(L)) == list(range(n))
    assert sorted(leafset(R)) == list(range(n))
    value = crt(L, R, n)
    # Symmetry check: swapping the roles of L and R must agree.
    assert crt(R, L, n) == value
    print(json.dumps({"interval": [str(value), str(value)]}))


if __name__ == "__main__":
    main()
