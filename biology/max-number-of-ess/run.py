#!/usr/bin/env python3
"""Exactly 27 ESSs for an explicit 9x9 symmetric matrix (non-progress).

A is block diagonal with three identical 3x3 blocks; each block has
diagonal entries -1 and off-diagonal entries -2, and entries between
blocks are 0.  The brief's quantity is the pair (n, N) with N a
certified number of ESSs (strict local maximizers of x^T A x on the
simplex) of an explicit n x n symmetric rational matrix, scored by
N^(1/n); the per-n record at n = 9 is U_9 >= 30 and the growth
record is 15120^(1/24) ~ 1.4933.  Here n = 9 and N = 27, score
27^(1/9) = 3^(1/3) ~ 1.4422, so this is explicitly NON-PROGRESS:
it neither beats the n = 9 record 30 nor the growth record.  [27, 27]
is the exact ESS count U(A) of this matrix, not a bound on U_9.

Exact verification: every nonempty support S (511 of them) is tested
in exact rational arithmetic.  For a strict local maximizer with
support S, necessarily (i) A_SS x_S = v*1, sum x_S = 1 has a unique
solution with x_i > 0 on S, (ii) v > (Ax)_j strictly for j not in S,
and (iii) A_SS is negative definite on {u : sum u = 0}; and
(i)-(iii) together are sufficient (the brief's verification
contract).  This program checks (i)-(iii) for every support, so the
count it prints is the exact number of ESSs, not only a lower bound.
Negative definiteness on the hyperplane is checked exactly by
Sylvester's criterion applied to the projected matrix in the basis
e_i - e_last of the hyperplane: -Q must have all leading principal
minors > 0.  The 27 ESS supports found are exactly the transversals
choosing one index from each block {0,1,2}, {3,4,5}, {6,7,8}, each
with x_i = 1/3 on its support and v = -1/3; the program asserts this
characterization as a cross-check.
"""
import json
from fractions import Fraction as Fr

n = 9
A = [[Fr(0)] * n for _ in range(n)]
for i in range(n):
    for j in range(n):
        if i // 3 == j // 3:
            A[i][j] = Fr(-1) if i == j else Fr(-2)

assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))


def solve(M, b):
    """Exact rational Gaussian elimination; None if singular."""
    m = len(b)
    Mx = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(m):
        piv = next((r for r in range(c, m) if Mx[r][c] != 0), None)
        if piv is None:
            return None
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        pv = Mx[c][c]
        Mx[c] = [v / pv for v in Mx[c]]
        for r in range(m):
            if r != c and Mx[r][c] != 0:
                f = Mx[r][c]
                Mx[r] = [v - f * w for v, w in zip(Mx[r], Mx[c])]
    return [Mx[i][m] for i in range(m)]


def det(M):
    m = len(M)
    Mx = [row[:] for row in M]
    d = Fr(1)
    for c in range(m):
        piv = next((r for r in range(c, m) if Mx[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            Mx[c], Mx[piv] = Mx[piv], Mx[c]
            d = -d
        d *= Mx[c][c]
        for r in range(c + 1, m):
            f = Mx[r][c] / Mx[c][c]
            Mx[r] = [v - f * w for v, w in zip(Mx[r], Mx[c])]
    return d


def is_ess(S):
    m = len(S)
    # (i) A_SS x - v*1 = 0, sum x = 1, unique solution, x > 0.
    M = [[A[i][j] for j in S] + [Fr(-1)] for i in S]
    M.append([Fr(1)] * m + [Fr(0)])
    sol = solve(M, [Fr(0)] * m + [Fr(1)])
    if sol is None:
        return False
    x, v = sol[:m], sol[m]
    if any(xi <= 0 for xi in x):
        return False
    # (ii) strict complementarity outside the support.
    full = [Fr(0)] * n
    for i, xi in zip(S, x):
        full[i] = xi
    Ax = [sum(A[i][j] * full[j] for j in range(n)) for i in range(n)]
    if any(Ax[j] >= v for j in range(n) if j not in S):
        return False
    # (iii) A_SS negative definite on {u : sum u = 0}, exactly.
    if m > 1:
        Q = [[A[S[i]][S[j]] - A[S[i]][S[-1]] - A[S[-1]][S[j]]
              + A[S[-1]][S[-1]] for j in range(m - 1)]
             for i in range(m - 1)]
        for k in range(1, m):
            minor = det([[-Q[i][j] for j in range(k)] for i in range(k)])
            if minor <= 0:
                return False
    return True


ess_supports = []
for mask in range(1, 1 << n):
    S = [i for i in range(n) if mask >> i & 1]
    if is_ess(S):
        ess_supports.append(tuple(S))

# Cross-check: exactly the one-per-block transversals.
expected = sorted((a, b, c) for a in range(3) for b in range(3, 6)
                  for c in range(6, 9))
assert sorted(ess_supports) == expected, ess_supports
count = len(ess_supports)
assert count == 27
print(f"n = 9, exact ESS count U(A) = {count} "
      f"(supports: one index from each block, x_i = 1/3, v = -1/3)")
print(json.dumps({"interval": [str(count), str(count)]}))
