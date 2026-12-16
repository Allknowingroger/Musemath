#!/usr/bin/env python3
"""Exact certificate: the 19-leaf caterpillar below is defined by
4 six-state characters, and 4 = ceil((19-3)/5) is the Semple-Steel
lower bound (cited from the brief), so 4 is optimal for this tree.

This is a single explicit instance.  It does NOT verify every binary
tree shape with 19 <= n <= N leaves and does not determine n_6;
labelled non-progress in the README.

Uniqueness argument verified here.  Let T' be any binary tree on the
same leaves on which all four characters are convex.  Every internal
edge of T' induces a split S | complement with 2 <= |S| <= 17.  For
each character, at most one state class meets both sides of such a
split: otherwise two vertex-disjoint connected state classes would
both contain the two endpoints of that edge (a connected set meeting
both sides of an edge of a tree contains both endpoints), impossible.
So every internal split of T' is "allowed" in the sense enumerated
below.  The enumeration shows the allowed splits are exactly the 16
internal splits of T.  A binary tree on 19 leaves has exactly 16
internal splits, so T' has the same split system as T, hence T' = T.
Thus the four characters define T.
"""
import json
from collections import deque

N = 19
# Caterpillar: spine internal vertices 19..35 in a path; leaves
# 0,1 hang from 19; leaf i+1 hangs from spine vertex 19+i for
# 1 <= i <= 15 (leaves 2..16); leaves 17,18 hang from 35.
EDGES = ([(0, 19), (1, 19)]
         + [(i + 1, 19 + i) for i in range(1, 16)]
         + [(17, 35), (18, 35)]
         + [(19 + i, 20 + i) for i in range(16)])
# Each character is given by 5 cut edges of T; the 6 connected
# components after cutting are its state classes (colouring every
# vertex by its component gives a convex extension to T).
CUTS = [
    [(21, 22), (34, 35), (29, 30), (26, 27), (31, 32)],
    [(33, 34), (30, 31), (27, 28), (19, 20), (23, 24)],
    [(20, 21), (34, 35), (15, 33), (25, 26), (22, 23)],
    [(28, 29), (8, 26), (22, 23), (32, 33), (24, 25)],
]
# Leaf state assignments induced by the cuts (asserted below).
ASSIGN = [
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5],
    [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5],
    [0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 3, 5, 5],
    [0, 0, 0, 0, 0, 1, 1, 2, 3, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5],
]


def adjacency(cuts=()):
    cut = {tuple(sorted(e)) for e in cuts}
    adj = {v: [] for v in range(36)}
    for a, b in EDGES:
        if tuple(sorted((a, b))) in cut:
            continue
        adj[a].append(b)
        adj[b].append(a)
    return adj


def components(cuts=()):
    adj = adjacency(cuts)
    seen = set()
    comps = []
    for s in range(36):
        if s in seen:
            continue
        comp = []
        queue = deque([s])
        seen.add(s)
        while queue:
            u = queue.popleft()
            comp.append(u)
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        comps.append(comp)
    return comps


def main():
    # T is a binary tree: 36 vertices, 35 edges, connected,
    # leaves 0..18 of degree 1, internal vertices of degree 3.
    assert len(EDGES) == 35
    adj = adjacency()
    assert all(len(adj[v]) == 1 for v in range(N))
    assert all(len(adj[v]) == 3 for v in range(N, 36))
    assert len(components()) == 1

    # Characters: 6 state classes each, convex on T by construction
    # (components after cutting 5 edges), assignments as stated.
    class_masks = []
    for cuts, assign in zip(CUTS, ASSIGN):
        comps = components(cuts)
        assert len(comps) == 6
        masks = []
        induced = [None] * N
        for state, comp in enumerate(comps):
            leaves = [v for v in comp if v < N]
            assert leaves  # every state occurs on a leaf
            masks.append(sum(1 << v for v in leaves))
            for v in leaves:
                induced[v] = state
        # Relabelling states may permute ASSIGN; compare partitions.
        assert {frozenset(i for i in range(N) if assign[i] == s)
                for s in range(6)} == \
               {frozenset(v for v in comp if v < N) for comp in comps}
        assert sorted(set(assign)) == list(range(6))
        class_masks.append(masks)

    # Internal splits of T, canonicalised to contain leaf 0.
    tree_splits = set()
    for e in EDGES:
        comps = components([e])
        assert len(comps) == 2
        sides = [sum(1 << v for v in comp if v < N) for comp in comps]
        if min(bin(s).count("1") for s in sides) >= 2:
            tree_splits.add(sides[0] if sides[0] & 1 else sides[1])
    assert len(tree_splits) == 16

    # Enumerate every split (canonical: contains leaf 0,
    # 2 <= |S| <= 17) and keep those allowed by all 4 characters:
    # at most one state class of each character meets both sides.
    full = (1 << N) - 1
    allowed = set()
    for mask in range(1 << N):
        if not mask & 1:
            continue
        size = bin(mask).count("1")
        if size < 2 or size > N - 2:
            continue
        comp = full ^ mask
        ok = True
        for masks in class_masks:
            crossing = sum(1 for cm in masks
                           if cm & mask and cm & comp)
            if crossing > 1:
                ok = False
                break
        if ok:
            allowed.add(mask)
    # Exactly T's internal splits are allowed: by the argument in
    # the module docstring, the 4 characters define T.
    assert allowed == tree_splits

    # Semple-Steel lower bound arithmetic (theorem cited from the
    # brief): ceil((19-3)/(6-1)) = 4, so 4 characters are optimal
    # for this tree.
    assert -(-(N - 3) // 5) == 4

    print(json.dumps({"interval": ["4", "4"]}))


if __name__ == "__main__":
    main()
