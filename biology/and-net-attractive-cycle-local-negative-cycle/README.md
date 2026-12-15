# And-nets with an attractive cycle: exhaustive verification for n <= 6

Claim: interval [6, 6], the largest dimension certified by this run.
For every dimension n <= 6, every and-net with an attractive cycle has
a local negative cycle. This is partial progress beyond the brief's
baseline (Tonello–Farcot–Chaouiya settle the general-map version for
n <= 5); it does not settle the question in general, and [6, 6] does
not assert that dimension 7 fails. Duplicate disclosure: there are 4
open PRs on this problem (#56, #318, #424, #587); their contents were
not read or used, and open work may already certify this or larger
dimensions.

## Method

An and-net is encoded by coefficients a[i][j] in {-1, 0, +1}, where
f_i(x) = 1 iff every literal is satisfied (a[i][j] = +1 needs x_j = 1,
a[i][j] = -1 needs x_j = 0, 0 means absent). An attractive cycle is a
cycle x^0 -> ... -> x^(L-1) -> x^0, L >= 2, with f(x^t) = x^(t+1);
consecutive states then differ in exactly one coordinate, matching
the brief's definition (each state has Hamming distance exactly 1
from its image).

Suppose a counterexample existed in dimension n <= 6. Rotate its
attractive cycle to start at its numerically smallest state s; all
other states exceed s and consecutive states differ in one coordinate.
run.py DFS-enumerates exactly such paths, pruning a path only when
some row i has no coefficient row left consistent with the transitions
seen so far (tracked as bitmasks over the 3^n row types). The true
rows are always consistent, so the true cycle is never pruned.

At each complete cycle (closure), an exact SAT instance over
pos[i][j] = [a[i][j] = +1] and neg[i][j] = [a[i][j] = -1] encodes
f(x^t) = x^(t+1) for all t: a target bit 1 forbids the opposite sign
in each column, and a target bit 0 is the clause that some literal of
that row is violated at x^t. Lazy blocking clauses are added one at a
time: if a satisfying assignment gives an and-net with a negative
directed cycle in some local graph G(f)(x) (arc u -> v present iff
a[v][u] != 0 and no other literal of row v is violated at x; negative
iff a[v][u] = -1), the clause negating "all those arcs are present at
x" is added. Such a clause excludes only and-nets that do have a local
negative cycle, so a hypothetical counterexample satisfies every
clause. The bundled DPLL solver (unit propagation plus exhaustive
branching, no heuristics that could prune a solution) proves UNSAT at
every closure; hence no counterexample exists for n <= 6. If a
counterexample were ever found, run.py raises instead of printing the
interval.

## Error analysis

There is no numerical error: the computation is exact Boolean/integer
enumeration. The only risks are logical, addressed above: completeness
of the cycle enumeration up to rotation (smallest state first, both
directions enumerated), soundness of the row-consistency pruning,
exactness of the SAT encoding of f on the cycle, soundness of the
blocking clauses, and exactness of DPLL. Negative-cycle detection
enumerates simple directed cycles from their smallest vertex; an
odd-parity closed walk contains an odd simple cycle, so detection is
complete. Runtime is about a minute, well inside the limits.
