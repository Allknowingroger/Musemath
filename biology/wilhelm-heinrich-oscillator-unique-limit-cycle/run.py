#!/usr/bin/env python3
"""Exact Hopf first Lyapunov coefficient for the Wilhelm-Heinrich oscillator
at rational parameters kappa = (3,1,1,1,1), i.e. a := kappa1-kappa4 = 2
= kappa3+kappa5 (the Hopf point of the brief).

System: x' = a x - x y,  y' = z - y,  z' = x - z   (kappa2=kappa3=kappa4=kappa5=1)
Equilibrium (a,a,a) = (2,2,2).  Shifted u=(x-2,y-2,z-2):
    u' = J u + (1/2) B(u,u),  J = [[0,-2,0],[0,-1,1],[1,0,-1]],
    B(u,v) = (-(u1 v2 + u2 v1), 0, 0)   (only nonlinearity is -u1 u2).
Characteristic polynomial of J: lambda^3+2 lambda^2+lambda+2
= (lambda+2)(lambda^2+1); eigenvalues -2, +-i (omega=1).

First Lyapunov coefficient by the multilinear-form formula (Kuznetsov),
with the explicit normalisation
    q = (1, -i/2, (1-i)/2),  J q = i q,
    p adjoint eigenvector, J^T p = -i p, <p,q> = sum conj(p_i) q_i = 1,
    l1 = (1/(2 omega)) Re[ <p, C(q,q,qbar)>
                            - 2 <p, B(q, J^{-1} B(q,qbar))>
                            + <p, B(qbar, (2 i omega I - J)^{-1} B(q,q))> ],
C = 0 (no cubic terms).  NOTE: l1 scales with |q|^2 under rescaling of q;
the value below is tied to the stated q (q1 = 1).  Its sign is invariant.

Exact result: l1 = -1/80 < 0, so the Hopf bifurcation is supercritical
(consistent with the brief).  Transversality in a: for general a the
characteristic polynomial at equilibrium (a,a,a) is
lambda^3+2 lambda^2+lambda+a, so d lambda/da = -1/(3 lambda^2+4 lambda+1);
at lambda=i this is 1/(2-4i) = (2+4i)/20, real part 1/10 > 0.  Hence for
a slightly above 2 (kappa1 slightly above 3) a small stable limit cycle
bifurcates into the positive orthant, and no small cycle bifurcates for
a slightly below 2.

NON-PROGRESS: the brief already records supercritical Hopf and existence
of a stable limit cycle for a > kappa3+kappa5.  This computation certifies
only the exact l1 value (under the stated normalisation) at one rational
parameter point; it says nothing about uniqueness or the maximum number
of periodic orbits, which remains open.  The printed interval encloses
l1, NOT the maximum number of periodic orbits.

All arithmetic is exact Gaussian-rational (fractions.Fraction pairs).
"""
import json
from fractions import Fraction as F

Z = (F(0), F(0)); O = (F(1), F(0)); I = (F(0), F(1))
def C(x): return (F(x), F(0))
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def mul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def conj(a): return (a[0], -a[1])
def scal(s, a): return (s*a[0], s*a[1])
def div(a, b):
    d = b[0]*b[0] + b[1]*b[1]
    assert d != 0
    return ((a[0]*b[0] + a[1]*b[1])/d, (a[1]*b[0] - a[0]*b[1])/d)

J = [[C(0), C(-2), C(0)], [C(0), C(-1), C(1)], [C(1), C(0), C(-1)]]

def matvec(M, v):
    out = []
    for row in M:
        s = Z
        for a, b in zip(row, v):
            s = add(s, mul(a, b))
        out.append(s)
    return out

def solve(M, b):
    n = 3
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != Z)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [div(x, pv) for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != Z:
                f = A[r][c]
                A[r] = [add(x, scal(F(-1), mul(f, y))) for x, y in zip(A[r], A[c])]
    x = [A[i][3] for i in range(n)]
    assert matvec(M, x) == list(b)
    return x

def ip(p, v):
    s = Z
    for a, b in zip(p, v):
        s = add(s, mul(conj(a), b))
    return s

def B(u, v):
    return [scal(F(-1), add(mul(u[0], v[1]), mul(u[1], v[0]))), Z, Z]

# Equilibrium and shifted quadratic part, checked symbolically at sample
# rational points against the original vector field (a=2).
def field(x, y, z):
    return (2*x - x*y, z - y, x - z)
assert field(F(2), F(2), F(2)) == (F(0), F(0), F(0))
for u in [(F(1), F(2), F(3)), (F(-1, 2), F(3, 4), F(5)), (F(7), F(-2), F(1, 3))]:
    lhs = field(2 + u[0], 2 + u[1], 2 + u[2])
    lin = (-2*u[1], -u[1] + u[2], u[0] - u[2])
    quad = (-u[0]*u[1], F(0), F(0))
    assert lhs == tuple(l + q for l, q in zip(lin, quad))

# Characteristic polynomial lambda^3+2lambda^2+lambda+2 = (lambda+2)(lambda^2+1):
# verify J annihilates it (Cayley-Hamilton direction we need: eigenvalues
# are roots; checked directly via eigenvectors below) and trace/det match.
assert J[0][0][0] + J[1][1][0] + J[2][2][0] == -2          # trace = -2
# det J = -2 (expand along first row: -(-2)*det[[0,1],[1,-1]] = 2*(-1))
assert 2 * (0*(-1) - 1*1) == -2

# Eigenvectors with the stated normalisation.
q = [O, (F(0), F(-1, 2)), (F(1, 2), F(-1, 2))]
assert matvec(J, q) == [mul(I, x) for x in q]              # J q = i q
p = [(F(2, 5), F(1, 5)), (F(-1, 5), F(-3, 5)), (F(1, 5), F(-2, 5))]
JT = [[J[j][i] for j in range(3)] for i in range(3)]
assert matvec(JT, p) == [scal(F(-1), mul(I, x)) for x in p]  # J^T p = -i p
assert ip(p, q) == O

qbar = [conj(x) for x in q]
Bqq = B(q, q)
Bqqb = B(q, qbar)
assert Bqqb == [Z, Z, Z]                                    # exact cancellation
term1 = ip(p, B(q, solve(J, Bqqb)))
M2 = [[add(scal(F(2), I) if i == j else Z, scal(F(-1), J[i][j]))
       for j in range(3)] for i in range(3)]
term2 = ip(p, B(qbar, solve(M2, Bqq)))
val = add(scal(F(-2), term1), term2)                        # C = 0
l1 = val[0] / 2                                             # omega = 1
assert l1 == F(-1, 80), l1
assert l1 < 0                                               # supercritical

# Transversality: d lambda/da at lambda=i for lambda^3+2lambda^2+lambda+a.
dlambda = div(C(-1), add(add(mul(C(3), mul(I, I)), mul(C(4), I)), O))
assert dlambda == (F(1, 10), F(1, 5))
assert dlambda[0] > 0

print(json.dumps({"interval": ["-1/80", "-1/80"]}))
