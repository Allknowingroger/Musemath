#!/usr/bin/env python3
"""Certified [1, 1] for competitive-lv3-limit-cycles (non-progress).

Normalized competitive Lotka-Volterra system (brief form)
    x_i' = x_i * sum_j a_ij (1 - x_j),   A = (a_ij) > 0,
with equilibrium x = (1,1,1).  For
    A0 = [[1,1,1],[1,1,3],[4,1,4]]
the characteristic polynomial of A0 is (lambda-6)(lambda^2+1), so the
Jacobian J = -A0 at (1,1,1) has eigenvalues -6, +i, -i: a Hopf point.
In shifted coordinates y = x - 1,
    y' = J y + (1/2) B(y,y),
    B_i(y,z) = -(y_i (A0 z)_i + z_i (A0 y)_i)   (no cubic term).
This program verifies, in exact Gaussian-rational arithmetic, the
eigenvectors q (J q = i q, q_3 = 1) and p (J^T p = -i p, p^H q = 1)
and the first Lyapunov coefficient by the standard multilinear formula
    l1 = (1/2) Re[ -2 <p, B(q, J^{-1} B(q, qbar))>
                   + <p, B(qbar, (2i - J)^{-1} B(q, q))> ]
       = 63/925 > 0.
For the family A(t) = A0 + t I (all entries > 0 for t > -1, rational
for rational t) the Jacobian eigenvalues at (1,1,1) are exactly
-6-t and -t +- i, so the pair crosses the imaginary axis with speed
-1 at t = 0 while the third eigenvalue stays negative.  With l1 > 0
the Hopf bifurcation is subcritical: for every sufficiently small
t > 0 there is a hyperbolic (unstable) limit cycle near (1,1,1),
hence in the positive orthant; choosing t rational gives a rational
matrix A(t) > 0 with at least one hyperbolic limit cycle.  The
interval [1, 1] is the number of cycles certified here, not a
maximum: explicitly non-progress against the brief's record 9
(unrefereed) / 4 (refereed) and progress threshold 10.
"""
import json
from fractions import Fraction as F

A = [[1, 1, 1], [1, 1, 3], [4, 1, 4]]

# --- exact Gaussian rationals as (re, im) pairs of Fractions ---
def c(a, b=0):
    return (F(a), F(b))

def add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def conj(x):
    return (x[0], -x[1])

def div(x, y):
    d = y[0] * y[0] + y[1] * y[1]
    assert d != 0
    return ((x[0] * y[0] + x[1] * y[1]) / d,
            (x[1] * y[0] - x[0] * y[1]) / d)

def csum(xs):
    r = c(0)
    for x in xs:
        r = add(r, x)
    return r

def matvec(M, v):
    return [csum(mul(M[i][j], v[j]) for j in range(3)) for i in range(3)]

def solve(M, b):
    n = 3
    Mx = [row[:] + [b[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if Mx[r][col] != c(0))
        Mx[col], Mx[piv] = Mx[piv], Mx[col]
        pv = Mx[col][col]
        Mx[col] = [div(x, pv) for x in Mx[col]]
        for r in range(n):
            if r != col and Mx[r][col] != c(0):
                f = Mx[r][col]
                Mx[r] = [add(x, mul((-f[0], -f[1]), y))
                         for x, y in zip(Mx[r], Mx[col])]
    return [Mx[i][3] for i in range(n)]

# --- characteristic polynomial of A0 is (lambda-6)(lambda^2+1) ---
tr = sum(A[i][i] for i in range(3))
m2 = sum(A[i][i] * A[j][j] - A[i][j] * A[j][i]
         for i, j in [(0, 1), (0, 2), (1, 2)])
det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
       - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
       + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
# char poly lambda^3 - tr lambda^2 + m2 lambda - det
assert (tr, m2, det) == (6, 1, 6), (tr, m2, det)
assert all(A[i][j] > 0 for i in range(3) for j in range(3))

J = [[c(-A[i][j]) for j in range(3)] for i in range(3)]

# eigenvectors, verified exactly
q = [c(F(-4, 5), F(-3, 5)), c(F(-4, 5), F(7, 5)), c(1)]
assert matvec(J, q) == [mul(c(0, 1), x) for x in q]          # J q = i q
p_raw = [c(-1, -2), c(-1, 1), c(1)]
JT = [[J[j][i] for j in range(3)] for i in range(3)]
assert matvec(JT, p_raw) == [mul(c(0, -1), x) for x in p_raw]  # J^T p = -i p
s = csum(mul(conj(p_raw[i]), q[i]) for i in range(3))
p = [div(x, conj(s)) for x in p_raw]                          # p^H q = 1
assert csum(mul(conj(p[i]), q[i]) for i in range(3)) == c(1)

def B(y, z):
    out = []
    for i in range(3):
        Ay = csum(mul(c(A[i][j]), y[j]) for j in range(3))
        Az = csum(mul(c(A[i][j]), z[j]) for j in range(3))
        v = add(mul(y[i], Az), mul(z[i], Ay))
        out.append((-v[0], -v[1]))
    return out

def inner(x):
    return csum(mul(conj(p[i]), x[i]) for i in range(3))

qb = [conj(x) for x in q]
term1 = mul(c(-2), inner(B(q, solve(J, B(q, qb)))))
M = [[add(c(0, 2) if i == j else c(0), mul(c(-1), J[i][j]))
      for j in range(3)] for i in range(3)]                   # 2i I - J
term2 = inner(B(qb, solve(M, B(q, q))))
l1 = add(term1, term2)[0] / 2
assert l1 == F(63, 925), l1
assert l1 > 0

# Family A(t) = A0 + t I: char. poly (lambda-(6+t))((lambda-t)^2+1)
# by shifting A0's polynomial, so Jacobian eigenvalues -6-t, -t +- i;
# crossing speed d(Re)/dt = -1 != 0, third eigenvalue < 0 near t = 0.
# Entries of A(t) are > 0 for t > -1.  Subcritical Hopf (l1 > 0):
# a hyperbolic limit cycle near (1,1,1) exists for small t > 0, and
# rational t > 0 gives a rational positive matrix.  Hence >= 1
# certified hyperbolic limit cycle; [1, 1] is the certified count.

print(json.dumps({"interval": ["1", "1"]}))
