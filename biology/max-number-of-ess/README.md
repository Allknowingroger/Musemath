# Exactly 27 ESSs for a 9x9 block-diagonal matrix (non-progress)

A is the symmetric integer 9x9 matrix that is block diagonal with
three identical 3x3 blocks, each block having diagonal entries -1
and off-diagonal entries -2; entries between blocks are 0.

The brief's quantity is the pair (n, N) with N a certified number of
ESSs (strict local maximizers of x^T A x on the simplex) of an
explicit n x n symmetric rational matrix, scored by N^(1/n). Here
n = 9 and N = 27, score 27^(1/9) = 3^(1/3) ≈ 1.4422. This is
explicitly non-progress: the per-n record at n = 9 is U_9 >= 30 and
the growth record is 15120^(1/24) ≈ 1.4933, and neither is beaten.
[27, 27] is the exact ESS count U(A) of this matrix, not a bound on
U_9 or on the growth constant.

run.py verifies the count exactly. Every one of the 511 nonempty
supports S is tested in exact rational arithmetic against the
brief's criteria: (i) A_SS x_S = v*1, sum x_S = 1 has a unique
solution with x_i > 0 on S; (ii) v > (Ax)_j strictly for j outside
S; (iii) A_SS is negative definite on {u : sum u = 0}, checked by
Sylvester's criterion on the projected matrix in the basis
e_i - e_last. Conditions (i)-(iii) are necessary and sufficient for
a strict local maximizer with support S, so testing all supports
gives the exact count. The ESS supports are exactly the 27
transversals choosing one index from each block {0,1,2}, {3,4,5},
{6,7,8}, each with x_i = 1/3 on its support and v = -1/3 (outside
indices in a represented block have (Ax)_j = -2/3 < -1/3); run.py
asserts this characterization as a cross-check.

Bounded progress attempts, heuristic only, nothing claimed: all 256
circulant 9x9 matrices with diagonal -1 and distance values in
{-2,-1,0,1} were scored by floating-point support enumeration
(best 27, attained by a relabelling of the matrix above), and 300
random symmetric perturbations of A at scales 0.25-1.0 never
exceeded 27.

Duplicate disclosure: 6 open PRs (#53, #183, #272, #445, #684,
#932) and 117 submitted recently at lease time; handoff/review
bodies not read or used, no upstream code read or copied, no
Builds-on claimed. Route: desk next re-dealt only skip-list
problems across 8 bounded attempts; this problem was leased by
explicit id after a 12-candidate crowding scout.
