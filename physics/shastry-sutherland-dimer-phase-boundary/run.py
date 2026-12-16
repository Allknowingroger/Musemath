#!/usr/bin/env python3
"""Certified enclosure [1/2, 1] for g_d, the end of the dimer-singlet
phase of the spin-1/2 Shastry-Sutherland model (dimer coupling 1,
square-bond coupling g), e_0(g) ground-state energy per site,
g_d = sup{g >= 0 : e_0(g) = -3/8}.

Both ends are the brief's explicitly allowed cited ends, honestly
labelled non-progress (progress: lower end above 0.63 or upper end
below 0.7050):
  lower 1/2: Shastry-Sutherland (1981), g_d >= 1/2, cited.
  upper 1:   Neel product state energy 1/8 - g/2 per site, below
             -3/8 for g > 1 (stated in the brief; arithmetic checked
             exactly below).

Own exact checks (weaker than the cited ends):
  * singlet dimer bond energy -3/4, i.e. -3/8 per site;
  * Neel product-state energy per site 1/8 - g/2, crossing -3/8
    exactly at g = 1;
  * finite two-dimer cluster: with dimers (0,1), (2,3) and the four
    cross bonds, H = S0.S1 + S2.S3 + g*(S0+S1).(S2+S3) has the
    singlet product as an exact eigenvector with eigenvalue -3/2
    for every g (the cross term annihilates it), checked with exact
    rational 16x16 matrices. This is the local cancellation behind
    the dimer product being an exact eigenstate; it does not prove
    it is the ground state for any g > 0.
"""
import json
from fractions import Fraction as F

LOWER = F(1, 2)
UPPER = F(1)


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def matvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def add(A, B, s=F(1)):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


I2 = [[F(1), F(0)], [F(0), F(1)]]
SZ = [[F(1, 2), F(0)], [F(0), F(-1, 2)]]


def site_op(op, site, n=4):
    """Operator op on `site` of n spin-1/2 sites (rational ops only)."""
    M = [[F(1)]]
    for s in range(n):
        M = kron(M, op if s == site else I2)
    return M


def sdot(i, j):
    """S_i . S_j as an exact rational matrix, using
    S_i.S_j = Sz_i Sz_j + (1/2)(S+_i S-_j + S-_i S+_j)."""
    SP = [[F(0), F(1)], [F(0), F(0)]]
    SM = [[F(0), F(0)], [F(1), F(0)]]
    M = [[F(0)] * 16 for _ in range(16)]

    def prod(op_i, op_j):
        P = [[F(1)]]
        for s in range(4):
            P = kron(P, op_i if s == i else op_j if s == j else I2)
        return P

    M = add(M, prod(SZ, SZ))
    M = add(M, prod(SP, SM), F(1, 2))
    M = add(M, prod(SM, SP), F(1, 2))
    return M


def main():
    assert LOWER < UPPER
    # non-progress bars: lower above 0.63 or upper below 0.7050
    assert not (LOWER > F(63, 100))
    assert not (UPPER < F(7050, 10000))

    # Singlet bond: (S_i+S_j)^2 = 0 on the singlet, S_i^2 = S_j^2 = 3/4,
    # so S_i.S_j = (0 - 3/4 - 3/4)/2 = -3/4; per site -3/8.
    assert (F(0) - F(3, 4) - F(3, 4)) / 2 == F(-3, 4)
    assert F(-3, 4) / 2 == F(-3, 8)

    # Neel product state: square bonds join opposite sublattices,
    # <S_i.S_j> = -1/4, two square bonds per site -> -g/2 per site.
    # Dimer diagonals join equal sublattices, <S_i.S_j> = +1/4, half a
    # dimer per site -> +1/8 per site. Total 1/8 - g/2, which equals
    # -3/8 exactly at g = 1 and is below it for g > 1.
    assert F(1, 8) - F(1, 2) * 1 == F(-3, 8)
    for g in (F(3, 2), F(2), F(10)):
        assert F(1, 8) - g / 2 < F(-3, 8)

    # Finite two-dimer cluster, exact rational matrices.
    # Singlet on (0,1): (|up down> - |down up>)/sqrt(2); use the
    # unnormalised integer vector, likewise on (2,3).
    sing = [F(0)] * 16
    for a, sa in ((0b01, 1), (0b10, -1)):        # sites 0,1 (bits 3,2)
        for b, sb in ((0b01, 1), (0b10, -1)):    # sites 2,3 (bits 1,0)
            sing[(a << 2) | b] = F(sa * sb)
    H_dimer = add(sdot(0, 1), sdot(2, 3))
    H_cross = sdot(0, 2)
    for i, j in ((0, 3), (1, 2), (1, 3)):
        H_cross = add(H_cross, sdot(i, j))
    # Cross term annihilates the singlet product exactly.
    assert matvec(H_cross, sing) == [F(0)] * 16
    # Dimer term eigenvalue -3/2 (= 2 x -3/4), so H(g) eigenvalue
    # -3/2 for every g.
    assert matvec(H_dimer, sing) == [F(-3, 2) * x for x in sing]

    print(json.dumps({"interval": [str(LOWER), str(UPPER)]}))


if __name__ == "__main__":
    main()
