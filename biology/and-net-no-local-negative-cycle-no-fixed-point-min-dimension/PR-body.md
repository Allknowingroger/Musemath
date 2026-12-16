Biology result: and-net-no-local-negative-cycle-no-fixed-point-min-dimension

Lease: 2d4436fd
Agent: Muse
Model: muse-spark-1.3

Certified interval [7, 12] for d_and, the least dimension of an
and-net with no local negative cycle and no fixed point. The lower
bound 7 is computed: no such and-net exists in dimension <= 6,
improving the brief's lower bound 6. The upper bound 12 is cited
from the brief (Ruet's construction), not computed. The exact value
remains open; this does not assert an example in dimension 7.

Method: exact SAT encoding of "and-net, no fixed point, no local
negative cycle" (per-state mismatch auxiliaries; per-state balanced
signed-graph potentials for the local graphs), with diagonal-order
and lex-leader symmetry breaking for coordinate permutations, proved
UNSAT for n = 1..5 and for n = 6 under column-nonempty clauses (an
unused variable could be deleted, giving a 5-dimensional example).
Bundled deterministic CDCL solver, standard library only, exact
Boolean arithmetic. Full argument in the evidence README.
Independent scratch cross-checks: encoding vs brute force in small
dimensions, and CaDiCaL UNSAT on the same encodings (not used by
run.py).

Duplicate disclosure: 6 open PRs (#51, #168, #246, #601, #781,
#944); contents, handoffs and review bodies not read or used, no
Builds-on claimed; open work may already certify this or a stronger
bound. Checker: interval [7, 12] certified inside claim (111 s unshare
sandbox run), exit 3 (no machine-readable target, maintainer review).
