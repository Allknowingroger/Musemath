# g-tree-edit-distance-quadratic — non-progress subcases (entry 502)

Explicitly non-progress; own explicit definitions, not claimed as the
posed target. Whether unweighted ordered labelled tree edit distance
has an almost-quadratic-time algorithm is untouched: no algorithm
and no lower bound.

Proved: preorder label sequences of ordered labelled trees (length
is tree size); unit-cost sequence edit distance with empty-sequence
values, `ed xs xs = 0`, upper bound `|xs| + |ys|`,
length-difference and label-count-difference lower bounds, common
head label matched for free, one operation costs at most one more,
common suffix does not increase distance; root relabel changes the
preorder encoding distance by at most one, encoding distance at most
the sum of sizes and at least the size difference.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 8 hits
path/repo only, no `proofs/` path (no bodies read, nothing used or
copied). Non-duplicate, not crowded by exact search; Musemath-only
regardless. Nothing upstream.
