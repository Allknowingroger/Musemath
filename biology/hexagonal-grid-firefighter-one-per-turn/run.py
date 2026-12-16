#!/usr/bin/env python3
"""Exhaustive boundary-protection search, hexagonal-grid firefighter.

Claim: [8, 8] = the number of initial turns within which containment is
ruled out for strategies that protect a boundary vertex every turn.
Explicitly non-progress and restricted: this does NOT decide whether the
hexagonal grid is 1-containable, and does NOT rule out strategies that
protect non-boundary vertices. See README.md.

Model: honeycomb graph on vertices (i, j, s), s in {0, 1}, with
  (i,j,0) adjacent to (i,j,1), (i-1,j,1), (i,j-1,1)
  (i,j,1) adjacent to (i,j,0), (i+1,j,0), (i,j+1,0).
This is 3-regular and bipartite (checked below on the finite window).
Fire starts at (0,0,0). Each turn: protect one boundary vertex
(unburnt, unprotected, adjacent to burnt), then every other boundary
vertex burns. Containment within T turns would require, at the start
of some turn <= T, a boundary of size <= 1 (protect the last boundary
vertex, or boundary already empty).

Method: breadth-first enumeration of ALL boundary-protection strategies
to depth 7, states (burnt, protected, boundary) as bitmasks,
canonicalised under the 6 automorphisms fixing the origin (formulas
below, adjacency preservation asserted), with candidate protections
deduplicated under the stabiliser of each state. The minimum boundary
size over all depth-7 states is asserted to be exactly 10, so at the
start of turn 8 every boundary-protection strategy still has >= 10
boundary vertices and cannot contain within 8 turns. A no-symmetry
brute-force enumeration to depth 5 cross-checks the canonicalisation.
Only vertices within distance 12 of the origin are indexed; depth-7
burnt/protected/boundary vertices lie within distance 8 (asserted),
so the finite window does not affect the search.
"""
import json


def nbrs(v):
    i, j, s = v
    if s == 0:
        return [(i, j, 1), (i - 1, j, 1), (i, j - 1, 1)]
    return [(i, j, 0), (i + 1, j, 0), (i, j + 1, 0)]


def trans(v, k):
    """The 6 automorphisms fixing (0,0,0): permutations of its 3
    incident directions, in (i, j, s) coordinates."""
    i, j, s = v
    t = -i - j - (1 if s else 0)
    return [(i, j, s), (j, i, s), (t, j, s), (t, i, s),
            (j, t, s), (i, t, s)][k]


R = 12
dist = {(0, 0, 0): 0}
frontier = [(0, 0, 0)]
for d in range(R):
    nxt = []
    for v in frontier:
        for u in nbrs(v):
            if u not in dist:
                dist[u] = d + 1
                nxt.append(u)
    frontier = nxt
verts = sorted(dist, key=lambda v: (dist[v], v))
idx = {v: k for k, v in enumerate(verts)}
N = len(verts)

# Graph sanity: 3-regular and bipartite on the interior, symmetries
# preserve adjacency and fix the origin.
for v in verts:
    if dist[v] < R - 1:
        assert len(set(nbrs(v))) == 3
        assert all(u[2] != v[2] for u in nbrs(v))
        for k in range(6):
            assert {trans(u, k) for u in nbrs(v)} == set(nbrs(trans(v, k)))
for k in range(6):
    assert trans((0, 0, 0), k) == (0, 0, 0)

nbrmask = []
for v in verts:
    m = 0
    for u in nbrs(v):
        if u in idx:
            m |= 1 << idx[u]
    nbrmask.append(m)
perms = [[idx[trans(v, k)] for v in verts] for k in range(6)]

# Byte tables for applying a permutation to a bitmask.
nch = (N + 7) // 8
tables = []
for k in range(6):
    tk = []
    for c in range(nch):
        tab = [0] * 256
        for byte in range(256):
            out = 0
            for bit in range(8):
                if byte >> bit & 1:
                    v = c * 8 + bit
                    if v < N:
                        out |= 1 << perms[k][v]
            tab[byte] = out
        tk.append(tab)
    tables.append(tk)


def permute(mask, k):
    tk = tables[k]
    out = 0
    c = 0
    while mask:
        out |= tk[c][mask & 255]
        mask >>= 8
        c += 1
    return out


def canon3(B, P, bnd):
    best = None
    bk = 0
    for k in range(6):
        key = (permute(B, k), permute(P, k))
        if best is None or key < best:
            best = key
            bk = k
    return best[0], best[1], permute(bnd, bk)


def boundary_from(spread, B, P):
    """Neighbours of `spread` outside B and P. When spread is the set
    of newly burnt vertices and B, P are the updated burnt/protected
    sets, this is the new boundary: old boundary vertices other than
    the protected one have all burnt (they are in spread), so every
    new boundary vertex is adjacent to spread."""
    m = 0
    x = spread
    while x:
        b = x & -x
        m |= nbrmask[b.bit_length() - 1]
        x ^= b
    return m & ~B & ~P


def bits(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b.bit_length() - 1)
        mask ^= b
    return out


origin = 1 << idx[(0, 0, 0)]
b0 = boundary_from(origin, origin, 0)
assert b0.bit_count() == 3

# --- cross-check: exact BFS without symmetry, to depth 5 ---
states = {(origin, 0, b0)}
exact_counts = [1]
exact_minbnd = [3]
for depth in range(5):
    nxt = set()
    for B, P, bnd in states:
        for v in bits(bnd):
            P2 = P | (1 << v)
            spread = bnd ^ (1 << v)
            B2 = B | spread
            nxt.add((B2, P2, boundary_from(spread, B2, P2)))
    states = nxt
    exact_counts.append(len(states))
    exact_minbnd.append(min(b.bit_count() for _, _, b in states))
print("exact BFS counts to depth 5:", exact_counts)
print("exact BFS min boundary to depth 5:", exact_minbnd)

# --- canonical BFS to depth 7 ---
states = {(origin, 0, b0)}
counts = [1]
minbnd = [3]
for depth in range(7):
    nxt = set()
    for B, P, bnd in states:
        assert bnd.bit_count() >= 2, "containment would be possible"
        stab = [k for k in range(6)
                if permute(B, k) == B and permute(P, k) == P]
        seen = set()
        for v in bits(bnd):
            if v in seen:
                continue
            for k in stab:
                seen.add(perms[k][v])
            P2 = P | (1 << v)
            spread = bnd ^ (1 << v)
            B2 = B | spread
            bnd2 = boundary_from(spread, B2, P2)
            nxt.add(canon3(B2, P2, bnd2))
    states = nxt
    counts.append(len(states))
    minbnd.append(min(b.bit_count() for _, _, b in states))
    print("depth", depth + 1, "canonical states", len(states),
          "min boundary", minbnd[-1])

assert counts == [1, 1, 2, 11, 84, 849, 11314, 192925], counts
assert minbnd == [3, 4, 5, 6, 7, 8, 9, 10], minbnd
# Cross-check agreement with the exact enumeration where they overlap:
# same minimum boundary at every depth <= 5.
assert minbnd[:6] == exact_minbnd
# Finite-window safety: everything reached is well inside radius R.
for B, P, bnd in states:
    for v in bits(B | P | bnd):
        assert dist[verts[v]] <= 8

print("minimum boundary after 7 turns (boundary-protection strategies):",
      minbnd[7])
print("hence no boundary-protection strategy contains within 8 turns")
print(json.dumps({"interval": ["8", "8"]}))
