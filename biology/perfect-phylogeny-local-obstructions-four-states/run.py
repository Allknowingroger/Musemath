#!/usr/bin/env python3
"""Certified [5, 5]: a minimally incompatible set of 5 four-state
characters on 5 taxa, explicitly non-progress (the brief's current
best is k = 5; progress needs k >= 6).

Matrix (rows = taxa, columns = characters, entries in {1,2,3,4}):

    1 1 2 2 2
    2 1 1 3 3
    3 2 1 1 4
    4 3 3 1 1
    1 4 4 4 1

Incompatibility certificate: the state-1 class of character i is
A_i = {taxa with entry 1 in column i}; the A_i form an induced
5-cycle in the partition-intersection graph: A_i meets A_{i+1}
(indices mod 5) and is disjoint from A_{i+2} and A_{i+3}.  In a
perfect phylogeny each A_i would induce a connected subtree, and
subtree intersection graphs of a tree are chordal (Buneman/Steel
chordal characterization, as cited in the brief); an induced C5 is
not chordal, so the five characters are incompatible.  This script
verifies the intersection pattern exactly.

Minimality: for each character omitted, an explicit perfect
phylogeny for the remaining four characters is embedded below
(tree nodes labelled by their state vector on the four characters;
every taxon occurs as a node) and verified exactly: the tree is
connected with n-1 edges and every state class induces a connected
subtree.  Compatibility is hereditary, so every proper subset is
compatible.

Hence k = 5 is attained: a minimally incompatible set of 5
four-state characters exists, so f(4) >= 5 if it exists.  This
equals the brief's known lower bound and is NOT progress.
"""
import itertools
import json

MAT = [
    (1, 1, 2, 2, 2),
    (2, 1, 1, 3, 3),
    (3, 2, 1, 1, 4),
    (4, 3, 3, 1, 1),
    (1, 4, 4, 4, 1),
]

# --- sanity: 5 taxa, 5 characters, states in {1,2,3,4}, each used
assert len(MAT) == 5 and all(len(r) == 5 for r in MAT)
for c in range(5):
    assert sorted(set(r[c] for r in MAT)) == [1, 2, 3, 4]

# --- incompatibility: state-1 classes form an induced C5
A = [frozenset(i for i, r in enumerate(MAT) if r[c] == 1) for c in range(5)]
print("state-1 classes:", [sorted(a) for a in A])
for i in range(5):
    for j in range(5):
        if i == j:
            continue
        adjacent = (j - i) % 5 in (1, 4)
        meets = bool(A[i] & A[j])
        assert meets == adjacent, (i, j, A[i], A[j])
print("induced C5 in partition-intersection graph: verified")
print("=> incompatible (subtree intersection graphs are chordal)")

# --- minimality: explicit phylogenies for each 4-character subset.
# TREES[omit] = (node labels on the remaining characters, edges).
TREES = {
    0: ([(1, 2, 2, 2), (1, 1, 3, 3), (2, 1, 1, 4), (3, 3, 1, 1),
         (4, 4, 4, 1)],
        [(0, 1), (1, 2), (2, 3), (3, 4)]),
    1: ([(1, 4, 4, 1), (1, 2, 2, 2), (2, 1, 3, 3), (3, 1, 1, 4),
         (4, 3, 1, 1)],
        [(0, 1), (0, 4), (2, 3), (3, 4)]),
    2: ([(1, 4, 4, 1), (1, 1, 2, 2), (2, 1, 3, 3), (3, 2, 1, 4),
         (4, 3, 1, 1)],
        [(0, 1), (0, 4), (1, 2), (3, 4)]),
    3: ([(1, 4, 4, 1), (1, 1, 2, 2), (2, 1, 1, 3), (3, 2, 1, 4),
         (4, 3, 3, 1)],
        [(0, 1), (0, 4), (1, 2), (2, 3)]),
    4: ([(1, 4, 4, 4), (1, 1, 2, 2), (2, 1, 1, 3), (3, 2, 1, 1),
         (4, 3, 3, 1)],
        [(0, 1), (1, 2), (2, 3), (3, 4)]),
}


def connected(nodes, adj, allowed):
    nodes = set(nodes)
    seen = {next(iter(nodes))}
    stack = list(seen)
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if u in allowed and u not in seen:
                seen.add(u)
                stack.append(u)
    return seen == nodes


for omit in range(5):
    chars = [c for c in range(5) if c != omit]
    labels, edges = TREES[omit]
    n = len(labels)
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert len(edges) == n - 1
    assert connected(range(n), adj, set(range(n)))
    # every taxon occurs as a node with its restricted state vector
    for row in MAT:
        assert tuple(row[c] for c in chars) in labels
    # every state class induces a connected subtree
    for ci in range(4):
        for s in (1, 2, 3, 4):
            nodes = [i for i, lab in enumerate(labels) if lab[ci] == s]
            if nodes:
                assert connected(nodes, adj, set(nodes)), (omit, ci, s)
    print("omit character %d: perfect phylogeny verified" % omit)

print("minimally incompatible set of 5 four-state characters: k = 5")
print(json.dumps({"interval": ["5", "5"]}))
