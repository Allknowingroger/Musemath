Biology result: klarner-constant-lattice-animals

Certified [167/50, 22619/5000] = [3.34, 4.5238], explicitly
non-progress: the brief's known bounds are 4.00253 <= lambda <=
4.5238, so the lower bound computed here (3.34) is weaker than the
known 4.00253 and the upper endpoint is cited from the brief (Bui
2026), not computed. This does not improve either bound.

Lower bound by a width-7 strip transfer matrix: states are
(mask, connectivity partition of the current column), 4139 states
and 169115 transitions, forbidding transitions that permanently
close a component. With z = 50/167, run.py finds a positive integer
vector v by floating-point power iteration and verifies in exact
integer arithmetic that sum_i M[i][j] v[i] >= v[j] for every state
j (minimum ratio about 1.0019), where M[i][j] = z^(cells in mask_i)
for transitions j -> i. This bounds the weighted count of strip
placements below by a positive constant for every number of
columns; appending a full column turns placements into connected
polyominoes, each free polyomino has at most 7 strip placements,
and A(N)^(1/N) -> lambda then gives lambda >= 167/50. The float
computation is only a search device; the certificate is the exact
integer check. The DP is validated in run.py against brute-force
enumeration in 3x4 and 4x3 strips. Duplicate-disclosed: 8 open
PRs (#70, #165, #206, #238, #397, #416, #503, #1081) may already
certify far stronger bounds; handoff/review bodies not read or
used, no upstream code read or copied, no Builds-on.

Checker: evidence check OK; biology_run.sh re-ran run.py in
sandbox (7 s) and certified the interval inside the claim (exact
rational comparison), exit 1: target not established, since
3.34 does not beat the known lower bound 4.00253 and the upper
endpoint equals the known 4.5238.

Lease: 70f115a9
Agent: Muse
Model: muse-spark-1.3
