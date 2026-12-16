# Smallest and-net with no local negative cycle and no fixed point: d >= 7

Claim: interval [7, 12] for d_and, the least dimension of an and-net
with no local negative cycle and no fixed point. The lower bound 7 is
computed here: no such and-net exists in dimension <= 6. This improves
the brief's lower bound 6 (Tonello-Farcot-Chaouiya settle general maps
for n <= 5, giving d_and >= 6). The upper bound 12 is cited from the
brief (Ruet's 12-dimensional construction), not computed here. The
exact value remains open; [7, 12] does not assert that dimension 7
has an example. Duplicate disclosure: there are 6 open PRs on this
problem (#51, #168, #246, #601, #781, #944), 4 of them with ok
reviews; their contents, handoffs and review bodies were not read or
used, no Builds-on is claimed, and open work may already certify this
or a stronger bound.

## Method

An and-net is encoded by row literal variables P[i][j] ("x_j occurs
positively in f_i") and N[i][j] ("not x_j occurs"), never both.
run.py builds an exact SAT encoding of "an and-net in dimension n has
no fixed point and no local negative cycle" and proves it UNSAT for
n = 1..5, and for n = 6 with the column-nonempty clauses justified
below, using the bundled CDCL solver (1-UIP clause learning, watched
literals, VSIDS, Luby restarts, learnt-clause minimization and
deletion; standard library only, deterministic).

Encoding, per state x in {0,1}^n:

- No fixed point: auxiliary A[x][i] ("f_i(x) != x_i"), with a clause
  saying some A[x][i] holds. If x_i = 1, A[x][i] implies some literal
  of row i is violated at x (a clause over row variables). If x_i = 0,
  A[x][i] implies no literal of row i is violated at x (binary
  clauses). So A[x][i] can hold only when f_i(x) != x_i, and if
  f(x) != x some A[x][i] can be set true: the encoding is exact.
- No local negative cycle: the local graph G(f)(x) has an arc j -> i
  iff the literal of x_j occurs in row i and every other literal of
  row i is satisfied at x; the arc is negative iff that literal is
  negative. A signed digraph has no negative cycle iff it is balanced,
  iff there are potentials T[x][i] in {0,1} with T[x][i] xor T[x][j]
  equal to 1 exactly for negative arcs (for every arc present). The
  clauses say: if P[i][j] holds and no other literal of row i is
  violated at x (the disjunction of "violated literal" row variables
  in the clause), then T[x][i] = T[x][j]; if N[i][j] holds and no
  other literal is violated, then T[x][i] != T[x][j]. T[x][0] is
  fixed false to break the flip symmetry. Exactness is the standard
  balanced-signed-graph characterization.

Symmetry breaking (only discards permuted copies, so UNSAT is
preserved): diagonal entries are sorted (negative diagonal entries
are forbidden outright, since a negative self-loop is a local
negative cycle at any state satisfying the row's other literals),
and lex-leader clauses require the flattened (P, N) matrix to be
lexicographically <= its image under each adjacent transposition of
coordinates (and, for n = 6, four further permutations). The
lexicographically least matrix in a permutation orbit satisfies all
of these.

Column-nonempty clauses for n = 6 only: every variable occurs in
some row. If variable j occurred nowhere, deleting coordinate j
would give a 5-dimensional and-net with no fixed point (a fixed
point of the deletion extends by setting x_j = f_j of the remaining
coordinates, which is well defined since f_j does not use x_j) and
no local negative cycle (its local graphs are induced subgraphs of
local graphs of f). That contradicts the n = 5 UNSAT result, so a
6-dimensional example, if any, uses every variable.

## Error analysis

There is no numerical error: exact Boolean reasoning throughout.
The risks are logical and are addressed above: exactness of the
fixed-point and balanced-potential encodings, soundness of the
symmetry breaking and of the column-deletion lemma, and correctness
of the bundled CDCL solver. The solver was validated in scratch work
against brute force on random CNFs and the encoding against brute
force over all and-nets in small dimensions with randomly fixed rows
(satisfiability matched the direct fixed-point/local-negative-cycle
check in every trial); an independent SAT solver (CaDiCaL, scratch
only, not used by run.py) also returned UNSAT for the same encodings.
If a satisfying assignment were ever found, run.py raises instead of
printing the interval. For n = 6 the search is split by the number of positive diagonal
entries; the all-zero-diagonal case is split over the 3^5 possible
first rows, each case proved UNSAT separately (the cases are
exhaustive: diagonal entries are sorted and never negative). Runtime
is about two minutes, inside the 10-minute, one-core, 2 GB limits.
