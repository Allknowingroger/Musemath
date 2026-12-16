#!/usr/bin/env python3
"""Certified upper bound mu <= 637/1000 for exponential FPP on Z^2.

Method (see README.md): restrict to the strip of rows y in {-1,0,1} and a
block of length L=7, from (0,0) to (7,0).  Block concatenation gives
mu <= E[T_block]/7.  We bound E[T_block] by an exact integer Bellman
supersolution over infected sets S (connected sets containing the start,
not yet containing the target):

  * a floating-point DP first computes E[S] approximately, by the exact
    recursion E[S] = 1/R + sum_v (m_v/R) E[S+v], where m_v is the number
    of boundary edges from S to v and R = sum_v m_v (competing Exp(1)
    boundary clocks; E[target in S] = 0);
  * the candidate supersolution is U[S] = (ceil(1e6 * E_float[S])
    + 2 * (number of vertices outside S)) / 1e6;
  * the float values are then discarded as evidence: the program checks,
    in exact integer arithmetic, for every reachable S,
        R * U_int[S] >= 1_000_000 + sum_v m_v * U_int[S+v]
    (with U_int = 0 when v is the target).  By induction on the number
    of vertices outside S this gives E[T_block] <= U[start].
  * finally it checks U_int[start] <= 7 * 637_000, i.e.
    mu <= E[T_block]/7 <= 637/1000.

The lower endpoint 3/10 is the published record quoted in the problem
brief (Alm & Parviainen 2002, via the brief); it is cited, not reproved.
The resulting interval [3/10, 637/1000] is explicitly NOT progress over
the brief's record upper bound 0.503.
"""
import json
import math
import sys
from functools import lru_cache

W = 1          # strip rows y = -1, 0, 1
L = 7          # block length
SCALE = 1_000_000
verts = [(x, y) for x in range(L + 1) for y in range(-W, W + 1)]
index = {v: i for i, v in enumerate(verts)}
N = len(verts)
adj_mask = [0] * N
for (x, y) in verts:
    i = index[(x, y)]
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        w = (x + dx, y + dy)
        if w in index:
            adj_mask[i] |= 1 << index[w]
START = index[(0, 0)]
TARGET = index[(L, 0)]


def boundary(mask):
    """List of (vertex, multiplicity) for vertices outside mask adjacent to it."""
    union = 0
    m = mask
    while m:
        lsb = m & -m
        union |= adj_mask[lsb.bit_length() - 1]
        m ^= lsb
    bnd = union & ~mask
    out = []
    while bnd:
        lsb = bnd & -bnd
        v = lsb.bit_length() - 1
        out.append((v, bin(adj_mask[v] & mask).count("1")))
        bnd ^= lsb
    return out


sys.setrecursionlimit(10000)


@lru_cache(maxsize=None)
def expected_float(mask):
    if mask >> TARGET & 1:
        return 0.0
    bnd = boundary(mask)
    R = sum(c for _, c in bnd)
    return 1.0 / R + sum(c * expected_float(mask | (1 << v)) for v, c in bnd) / R


def main():
    e_start = expected_float(1 << START)
    # Rebuild the list of non-target states by BFS over boundary moves
    # (the float cache also contains target-containing states).
    seen = {1 << START}
    frontier = [1 << START]
    order = []
    while frontier:
        nxt = []
        for mask in frontier:
            order.append(mask)
            for v, _ in boundary(mask):
                if v == TARGET:
                    continue
                nm = mask | (1 << v)
                if nm not in seen:
                    seen.add(nm)
                    nxt.append(nm)
        frontier = nxt
    assert len(order) < expected_float.cache_info().currsize

    # Candidate supersolution, scaled by SCALE, as exact integers.
    U = {}
    for mask in order:
        remaining = N - bin(mask).count("1")
        U[mask] = math.ceil(expected_float(mask) * SCALE) + 2 * remaining

    # Exact integer verification of the Bellman supersolution inequality.
    worst_slack = None
    for mask in order:
        bnd = boundary(mask)
        R = sum(c for _, c in bnd)
        rhs = SCALE + sum(c * (0 if v == TARGET else U[mask | (1 << v)])
                          for v, c in bnd)
        slack = R * U[mask] - rhs
        assert slack >= 0, (mask, slack)
        if worst_slack is None or slack < worst_slack:
            worst_slack = slack

    u_start = U[1 << START]
    assert u_start <= L * 637_000, u_start
    print(f"states={len(order)} E_float[start]={e_start:.6f} "
          f"U_int[start]={u_start} bound={u_start / (SCALE * L):.6f} "
          f"worst_bellman_slack={worst_slack}", file=sys.stderr)
    print(json.dumps({"interval": ["3/10", "637/1000"]}))


if __name__ == "__main__":
    main()
