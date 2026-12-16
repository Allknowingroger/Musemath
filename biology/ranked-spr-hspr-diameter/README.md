# Exact HSPR diameter for n = 8: Δ(8) = 9

## Claim

The diameter of the HSPR (ranked subtree prune and regraft) graph on
ranked phylogenetic trees with 8 labelled leaves is exactly **9**,
agreeing with the conjectured formula ⌊3(n−2)/2⌋ at n = 8. The claim
interval is `[9, 9]`. This settles the n = 8 case only; Δ(9) and the
general formula remain open, and nothing is claimed about RSPR.

Duplicate disclosure: at lease time the desk listed 7 open pull
requests on this problem (#57, #125, #232, #242, #296, #624, #682).
Their contents, and all handoff/review bodies, were not read or used;
the computation below was written independently from the problem
brief. Open work may already certify this or more.

## Encoding and enumeration

Leaves are 0..7 (rank 0); the internal vertex of rank i is node 7+i.
A ranked tree is encoded by the parent rank of each node 0..13 (the
root, node 14, is omitted), packed into 3-bit fields of a 64-bit
integer. `run.py` enumerates all ranked trees by the merge process:
at rank i, choose two currently active roots and merge them under the
rank-i vertex. It asserts the count 8!·7!/2^7 = 1,587,600 and that
all codes are distinct.

## Move generator

Fix a move at internal rank i with children A and B, and prune A.
After suppressing the rank-i vertex, an edge of the remaining tree
spans rank i exactly when it is the parent edge of a root that was
active just before rank i, other than A: either B (subdividing it
recreates the original tree) or another active component C, i.e. a
node of rank < i whose parent rank is > i. Subdividing C's parent
edge by the new rank-i vertex gives rank-i children A and C, attaches
B to the old parent of the rank-i vertex, and attaches the rank-i
vertex to the old parent of C. Pruning B instead is symmetric. For
i = 7 there is no C and the above-root move recreates the tree, so
there are Σ_{i=1}^6 2(7−i) = 42 neighbours. Each move is reversible
by the same construction at rank i in the new tree (prune C, regraft
onto the then-active component B), so the generated adjacency is the
undirected HSPR graph. The program asserts every generated neighbour
code is one of the enumerated states. As a generator check outside
the submitted program, the same construction reproduced the known
diameters 0, 1, 3, 4, 6 for n = 2..6 by all-source BFS and
eccentricity 7 from sampled sources at n = 7.

## Shape representatives

Leaf relabelling is an automorphism of the HSPR graph, so
eccentricity depends only on the ranked-tree shape. The program
canonicalises shapes bottom-up: a leaf has id 0, and the rank-i
vertex receives a fresh global id for the key (i, unordered pair of
child ids). Two ranked subtrees therefore share an id iff they differ
only by a leaf relabelling, and grouping states by root id gives the
shape classes. There are 272 shapes at n = 8; one representative of
each is retained.

## Reachability bitsets

For each vertex v the program maintains a 272-bit set of the
representatives at distance ≤ d from v, initially d = 0 at the
representatives themselves. Each step ORs in the bitsets of all 42
neighbours, which is exactly one BFS layer simultaneously for all
representatives. After 8 steps some representative still does not
reach every vertex — the program prints an explicit pair of codes at
distance ≥ 9 (one such pair: representative code 4308290845047,
whose merges by rank are {7,8}, {6,[1]}, {5,[2]}, {4,[3]}, {3,[4]},
{2,[5]}, {1,[6]} with leaves numbered 1..8 and [i] the rank-i
vertex; and code 4386060543179, merges {2,6}, {4,5}, {1,3},
{8,[3]}, {7,[1]}, {[2],[4]}, {[5],[6]}). After 9 steps every
representative reaches every vertex. Since every tree is a leaf
relabelling of a representative, every eccentricity is ≤ 9, and the
explicit pair gives diameter ≥ 9. Hence Δ(8) = 9 exactly.

## Error analysis

There is no floating-point or approximate step: enumeration,
canonicalisation, adjacency and bitset propagation are exact integer
operations, with assertions on the state count, code distinctness,
two children per internal vertex, candidate counts per rank, and
neighbour membership in the state set. The only mathematical inputs
are the move-generator derivation and the shape/eccentricity
argument above. Runtime is about a minute and memory well under
2 GB (adjacency 1,587,600×42 uint32; two bitset arrays of
1,587,600×5 uint64).
