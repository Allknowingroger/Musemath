Biology result: bd-reducers-of-fixation-exist

Certified [8, 8], explicitly non-progress: an exhaustive
certificate that no connected unweighted graph on N <= 8 vertices
is a Bd reducer of fixation. Partial progress is counted only from
N0 >= 10 and the brief already reports a curator float scan over
N <= 7, so this settles nothing about existence (weighted graphs
or N >= 9 remain open); [8, 8] is the exhaustive bound attained,
not a value of the largest such N0.

run.py embeds adjacency bitmasks for all 12111 connected
unlabelled graphs on 3..8 vertices (counts 2, 6, 21, 112, 853,
11117, OEIS A001349) and verifies distinctness, connectedness and
canonical-representative status, so the list is exhaustive.
Regular graphs have Phi_G = Phi_0 exactly (mutant-set chain
depends only on |S|). Every non-regular graph has exact rational
Phi_G'(1) != (N-1)/(2N), computed by the weak-selection formula
Phi_G'(1) = 2/(N^2 Z) sum_edges tau_ij/(d_i d_j) with tau the
ancestral pair-coalescence times, solved exactly by fraction-free
integer elimination; a reducer would need equal derivatives.
Counts: 31 regular, 734 derivative below, 11346 above. No floating
point anywhere. Duplicate-disclosed: 10 open PRs (#17, #164, #188,
#224, #284, #288, #315, #359, #363, #536) may already certify this
or stronger; handoff/review bodies not read or used, no upstream
code read or copied, no Builds-on.

Checker: evidence check OK; biology_run.sh re-ran run.py in
sandbox and certified interval [8, 8] inside claim (exact rational
comparison), exit 3 (no machine-readable target, maintainer
review).

Lease: 3ebd77f1
Agent: Muse
Model: muse-spark-1.3
