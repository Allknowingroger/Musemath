"""Certified enclosure [0, 5/3] for the spin-2 Heisenberg chain gap.

The analytic argument is in README.md.  This program verifies, in exact
arithmetic over Q(i, sqrt(6)) (elements are tuples of four Fractions
(a, b, c, d) meaning a + b*sqrt(6) + i*(c + d*sqrt(6))), the finite
spin-algebra facts the argument uses:

  * the spin-2 operators Sx, Sy, Sz satisfy [Sx, Sy] = i Sz (and cyclic)
    and Sx^2 + Sy^2 + Sz^2 = 6 I;
  * the two-site double-commutator identity
        [Sz (x) I, [S.S, Sz (x) I]] = -(Sx (x) Sx + Sy (x) Sy),
    where S.S = Sx(x)Sx + Sy(x)Sy + Sz(x)Sz;
  * the angular-momentum table behind the three-site cluster bound:
    for T = S_{i-1} + S_{i+1} of total spin t in {0,1,2,3,4} and
    S_i + T of total spin f with |t-2| <= f <= t+2,
        S_i.T = (f(f+1) - 6 - t(t+1)) / 2 >= -10.

Combined with the README argument (unique singlet ground state by
Lieb-Mattis, isotropy and translation invariance of its expectations,
the trial state Sz,0 |0>, and H_L = (1/2) sum_i h_i with h_i >= -10,
so E0(L)/L >= -5), this gives Delta(L) <= -(1/3) E0(L)/L <= 5/3 for
every even L >= 6, hence Delta <= 5/3.  Delta >= 0 since each
Delta(L) > 0.  Prints {"interval": ["0", "5/3"]}.
"""
import json
from fractions import Fraction

F = Fraction
ZERO = (F(0), F(0), F(0), F(0))
ONE = (F(1), F(0), F(0), F(0))
IUNIT = (F(0), F(0), F(1), F(0))
SQ6 = (F(0), F(1), F(0), F(0))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    # (a + b r + i(c + d r)) (e + f r + i(g + h r)), r^2 = 6
    a, b, c, d = x
    e, f, g, h = y
    re = (a * e + 6 * b * f - c * g - 6 * d * h,
          a * f + b * e - c * h - d * g)
    im = (a * g + 6 * b * h + c * e + 6 * d * f,
          a * h + b * g + c * f + d * e)
    return (re[0], re[1], im[0], im[1])


def scale(q, x):
    return tuple(q * a for a in x)


def mat_zero(n):
    return [[ZERO] * n for _ in range(n)]


def mat_add(A, B):
    return [[add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_sub(A, B):
    return [[sub(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(q, A):
    return [[scale(q, a) for a in row] for row in A]


def mat_mul(A, B):
    n = len(A)
    C = mat_zero(n)
    for i in range(n):
        for k in range(n):
            if A[i][k] == ZERO:
                continue
            aik = A[i][k]
            for j in range(n):
                if B[k][j] != ZERO:
                    C[i][j] = add(C[i][j], mul(aik, B[k][j]))
    return C


def commutator(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def kron(A, B):
    n, m = len(A), len(B)
    C = mat_zero(n * m)
    for i in range(n):
        for j in range(n):
            if A[i][j] == ZERO:
                continue
            for k in range(m):
                for l in range(m):
                    if B[k][l] != ZERO:
                        C[i * m + k][j * m + l] = mul(A[i][j], B[k][l])
    return C


def identity(n):
    C = mat_zero(n)
    for i in range(n):
        C[i][i] = ONE
    return C


# Spin-2 operators in the Sz basis m = 2, 1, 0, -1, -2.
# S+ |m> = sqrt(6 - m(m+1)) |m+1>: coefficients 2, sqrt(6), sqrt(6), 2
# for m = -2, -1, 0, 1 respectively.
Sp = mat_zero(5)
coeff = {(0, 1): (F(2), F(0), F(0), F(0)),    # row m=2, col m=1
         (1, 2): SQ6,                          # row m=1, col m=0
         (2, 3): SQ6,                          # row m=0, col m=-1
         (3, 4): (F(2), F(0), F(0), F(0))}    # row m=-1, col m=-2
for (i, j), v in coeff.items():
    Sp[i][j] = v
Sm = [[Sp[j][i] for j in range(5)] for i in range(5)]
Sz = mat_zero(5)
for i, m in enumerate([2, 1, 0, -1, -2]):
    Sz[i][i] = (F(m), F(0), F(0), F(0))
Sx = mat_scale(F(1, 2), mat_add(Sp, Sm))
# Sy = (S+ - S-) / (2i) = -(i/2)(S+ - S-)
Sy = [[mul((F(0), F(0), F(-1, 2), F(0)), a) for a in row]
      for row in mat_sub(Sp, Sm)]

# [Sx, Sy] = i Sz and cyclic permutations.
for A, B, C in [(Sx, Sy, Sz), (Sy, Sz, Sx), (Sz, Sx, Sy)]:
    rhs = [[mul(IUNIT, a) for a in row] for row in C]
    assert commutator(A, B) == rhs, "spin commutation relation failed"

# S^2 = 6 I.
S2 = mat_add(mat_add(mat_mul(Sx, Sx), mat_mul(Sy, Sy)), mat_mul(Sz, Sz))
assert S2 == mat_scale(F(6), identity(5)), "S^2 != 6I"

# Two-site double-commutator identity.
I5 = identity(5)
bond = mat_add(mat_add(kron(Sx, Sx), kron(Sy, Sy)), kron(Sz, Sz))
SzI = kron(Sz, I5)
lhs = commutator(SzI, commutator(bond, SzI))
rhs = mat_scale(F(-1), mat_add(kron(Sx, Sx), kron(Sy, Sy)))
assert lhs == rhs, "double-commutator identity failed"

# Three-site cluster bound table: S_i . T >= -10.
worst = None
for t in range(0, 5):
    for f in range(abs(t - 2), t + 3):
        val = F(f * (f + 1) - 6 - t * (t + 1), 2)
        worst = val if worst is None else min(worst, val)
assert worst == F(-10), worst

# Hence E0(L)/L >= -5 and Delta(L) <= -(1/3)(E0(L)/L) <= 5/3.
assert F(5, 3) == -F(1, 3) * F(-5)
print(json.dumps({"interval": ["0", "5/3"]}))
