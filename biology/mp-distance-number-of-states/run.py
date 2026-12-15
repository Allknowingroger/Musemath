#!/usr/bin/env python3
"""Exact tightness example for mp-distance-number-of-states (non-progress).

Trees on leaves 0..7 (Newick, rooted at an internal node for display):
  T1 = (1,3,(((5,4),0),((6,7),2)));
  T2 = (4,6,(5,((1,0),(2,(3,7)))));
Edge lists below are the unrooted binary trees.

The program verifies, by complete exact enumeration (no floating point):
  * d_MP(T1,T2) = 3, by enumerating ALL set partitions of the 8 leaves
    (every character up to relabelling of states; Bell(8) = 4140) and
    computing both Fitch parsimony scores exactly.  This does not rely
    on the theorem that the maximum is attained by a convex character.
  * s(T1,T2) = 4, by enumerating all convex characters of T1 and of T2
    (one per subset of edges cut, deduplicated by the induced leaf
    partition; states = leaf-bearing components, score on its own tree
    = states - 1) and taking the minimum number of states among those
    attaining the difference 3.
Hence s - d_MP = 1 exactly: the bound s <= k+1 conjectured in the brief
would be tight on this pair, and the known necessary condition s >= k+1
(for every k, per the brief) is attained at k = 3.  This is explicitly
NOT progress: a counterexample needs s >= k+2, i.e. s - k >= 2.
The claimed interval [1, 1] is the exact value of s - d_MP for this pair.
"""
import json
from collections import defaultdict

N = 8
EDGES1 = [(8, 1), (8, 3), (9, 5), (9, 4), (10, 9), (10, 0), (11, 6),
          (11, 7), (12, 11), (12, 2), (13, 10), (13, 12), (8, 13)]
EDGES2 = [(8, 4), (8, 6), (9, 5), (9, 8), (10, 1), (10, 0), (11, 9),
          (11, 10), (12, 3), (12, 7), (13, 2), (13, 12), (11, 13)]
WITNESS = (0, 0, 1, 2, 3, 1, 3, 2)  # convex on T2, 4 states


class Tree:
    def __init__(self, edges):
        self.edges = edges
        adj = defaultdict(list)
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        # binary check: leaves degree 1, internal degree 3
        assert len(edges) == 2 * N - 3
        for u in range(N):
            assert len(adj[u]) == 1
        for u in range(N, 2 * N - 2):
            assert len(adj[u]) == 3
        root = N
        parent = {root: -1}
        order = [root]
        for u in order:
            for v in adj[u]:
                if v not in parent:
                    parent[v] = u
                    order.append(v)
        assert len(order) == 2 * N - 2  # connected
        self.post = list(reversed(order))
        self.children = defaultdict(list)
        for v, p in parent.items():
            if p >= 0:
                self.children[p].append(v)

    def fitch(self, labels):
        sets = {}
        score = 0
        for u in self.post:
            if u < N:
                sets[u] = 1 << labels[u]
            else:
                ch = self.children[u]
                s = sets[ch[0]]
                for c in ch[1:]:
                    t = sets[c]
                    if s & t:
                        s &= t
                    else:
                        s |= t
                        score += 1
                sets[u] = s
        return score

    def convex_characters(self):
        """All distinct leaf partitions induced by cutting edge subsets."""
        m = len(self.edges)
        seen = set()
        nodes = list(range(2 * N - 2))
        for mask in range(1 << m):
            parent = {u: u for u in nodes}

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            for i, (a, b) in enumerate(self.edges):
                if not (mask >> i) & 1:
                    ra, rb = find(a), find(b)
                    if ra != rb:
                        parent[ra] = rb
            comp = {}
            labels = []
            for leaf in range(N):
                r = find(leaf)
                if r not in comp:
                    comp[r] = len(comp)
                labels.append(comp[r])
            t = tuple(labels)
            if t not in seen:
                seen.add(t)
                yield t, len(comp)


def all_partitions():
    """Restricted-growth strings: every character up to state relabelling."""
    labels = []

    def rec(mx):
        if len(labels) == N:
            yield tuple(labels)
            return
        for c in range(mx + 2):
            labels.append(c)
            yield from rec(max(mx, c))
            labels.pop()

    yield from rec(-1)


def main():
    t1, t2 = Tree(EDGES1), Tree(EDGES2)

    # d_MP by complete enumeration over all characters.
    k = 0
    count = 0
    for labels in all_partitions():
        count += 1
        d = abs(t1.fitch(labels) - t2.fitch(labels))
        if d > k:
            k = d
    assert count == 4140, count
    assert k == 3, k

    # Witness: convex on T2 with 4 states, scores 6 on T1 and 3 on T2.
    assert t1.fitch(WITNESS) == 6
    assert t2.fitch(WITNESS) == 3
    assert len(set(WITNESS)) == 4

    # s: minimum states among optimal characters convex on T1 or T2.
    s = None
    for ta, tb in ((t1, t2), (t2, t1)):
        for labels, c in ta.convex_characters():
            # score on ta is c-1 (each state class is one component)
            assert ta.fitch(labels) == c - 1
            if tb.fitch(labels) - (c - 1) == k:
                if s is None or c < s:
                    s = c
    assert s == 4, s

    print(f"d_MP = {k} (all {count} leaf partitions enumerated)")
    print(f"s = {s} (minimum states of an optimal convex character)")
    print(f"s - d_MP = {s - k} (counterexample would need >= 2; "
          f"this is a tightness example, not progress)")
    print(json.dumps({"interval": [str(s - k), str(s - k)]}))


if __name__ == "__main__":
    main()
