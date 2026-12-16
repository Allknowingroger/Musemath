# Semple–Steel threshold, r = 6: one explicit tree defined by 4 characters

**Certified interval [4, 4], explicitly non-progress.** This is a
single explicit instance at the threshold size n = 19: the caterpillar
tree in `run.py` (spine of 17 internal vertices, leaves 0–18 attached
as listed there) is defined by 4 six-state characters, and
4 = ⌈(19−3)/(6−1)⌉ is the Semple–Steel lower bound quoted in the
brief, so 4 is the minimum possible for this tree. It does **not**
verify every binary tree shape with 19 ≤ n ≤ N leaves for any N, does
not raise the verified range, and does not determine n₆. [4, 4] is
the exact minimum defining-set size for this one tree, not a value of
the brief's quantity N. Duplicate-disclosed: 5 open PRs on this
problem at lease time; handoff/review bodies were not read or used
and no upstream code was read or copied.

## Characters

Each character is specified by 5 cut edges of the tree; the 6
connected components after cutting are its state classes, so
colouring every vertex by its component is a convex extension to the
tree. The induced leaf state assignments (leaves 0–18) are

- 0000111112223344455
- 0011112222333444555
- 0001122233333334355 (15 is a singleton state; 16 shares state 3)
- 0000011232244445555 (8 is a singleton state)

`run.py` asserts these partitions agree with the cut components.

## Why the characters define the tree

Let T′ be any binary tree on leaves 0–18 on which all four characters
are convex. Each internal edge of T′ induces a split S | complement
with 2 ≤ |S| ≤ 17. For each character, at most one state class meets
both sides of the split: a connected state class meeting both sides
of an edge of a tree contains both endpoints of that edge, and two
state classes are vertex-disjoint, so two of them cannot both do so.
Hence every internal split of T′ is "allowed": for every character,
at most one state class crosses it.

`run.py` enumerates all 2¹⁹ leaf subsets, canonicalises splits to
contain leaf 0 with 2 ≤ |S| ≤ 17, and checks the crossing condition
exactly (integer bitmasks). Exactly 16 splits are allowed, and they
are precisely the 16 internal splits of the caterpillar. A binary
tree on 19 leaves has exactly 16 internal splits, so T′ has the same
split system as the caterpillar and therefore equals it. The four
characters define the tree. Optimality of 4 is the cited
Semple–Steel bound ⌈(n−3)/(r−1)⌉ at n = 19, r = 6; the arithmetic
is asserted in `run.py`, the theorem itself is cited, not reproved.

## Search disclosure (heuristic only, nothing claimed)

The character set was found by own simulated annealing over sets of
4 × 5 cut edges of the caterpillar, scored by the number of allowed
splits beyond the tree's own 16 (random restarts reached 2 extra
splits; annealing reached 0). The same bounded search on a balanced
19-leaf tree reached 1 extra split and on one random tree 0; neither
is claimed here. No conclusion about other tree shapes is drawn.
