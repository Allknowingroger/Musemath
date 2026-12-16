# Klarner constant: certified [167/50, 22619/5000], explicitly non-progress

Interval claimed: lambda in [3.34, 4.5238]. This is **not progress**:
the brief's known bounds are 4.00253 <= lambda <= 4.5238, so the lower
bound computed here (3.34) is weaker than the known 4.00253, and the
upper endpoint 4.5238 is cited from the brief (Bui, arXiv:2511.00461),
not computed here. Duplicate-disclosed: 8 open PRs (#70, #165, #206,
#238, #397, #416, #503, #1081) exist on this problem; their
handoff/review bodies were not read or used, no upstream code was read
or copied, and open work may already certify far stronger bounds.

## Method (lower bound)

Width-7 strip transfer matrix. A state is (mask, partition): the
occupied rows of the current column of a 7-row strip, partitioned by
connectivity through the columns processed so far. Adding a nonempty
next mask merges blocks by vertical adjacency in the new column and
horizontal adjacency to the old column; transitions that would leave
an old block with no horizontal edge to the new column are forbidden
(that block could never reach later columns, since any grid path from
columns < t to columns > t passes through column t). Walks of this
automaton (4139 states, 169115 transitions) are in bijection with
placements in the strip whose every column is nonempty and whose every
component meets the last column.

With z = 50/167 and M[i][j] = z^(cells in mask_i) for transitions
j -> i, run.py finds a positive integer vector v by floating-point
power iteration and then verifies in exact integer arithmetic that
sum_i M[i][j] v[i] >= v[j] for every state j (the float computation is
only a search device; the certificate is the exact check, with
minimum ratio about 1.0019). Starting from the single-cell initial
state, this gives sum_n a[n,k] z^n >= c > 0 for all k, where a[n,k]
counts the placements above with k columns and n cells. Appending a
full column of 7 cells makes each placement a connected polyomino of
n+7 cells, injectively for fixed n, k; a free polyomino has at most 7
placements in the strip, so a[n,k] <= 7 A(n+7). Hence some
N in [k+7, 7k+7] has A(N)^(1/N) >= (1/z) * o(1) as k -> infinity, and
since A(N)^(1/N) -> lambda, lambda >= 1/z = 167/50 = 3.34.

## Error analysis

No floating-point quantity enters the proof: the Perron vector is
rounded to integers and the key inequality is re-verified exactly
(multiplied through by 167^7). The DP implementation is validated
inside run.py against brute-force enumeration of connected placements
in 3x4 and 4x3 strips (counts by size agree exactly). The only cited
inputs are the existence of the limit A(N)^(1/N) -> lambda and the
upper bound 4.5238, both from the problem brief.
