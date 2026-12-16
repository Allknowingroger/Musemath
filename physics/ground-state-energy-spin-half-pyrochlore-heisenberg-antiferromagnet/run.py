#!/usr/bin/env python3
"""Exact certified enclosure [-3/4, -3/8] for the thermodynamic-limit
ground-state energy per site e0 of the spin-1/2 Heisenberg
antiferromagnet (J = 1) on the pyrochlore lattice.

Lower end: every nearest-neighbour bond lies in exactly one
tetrahedron and there is 1/2 tetrahedron per site, so on any periodic
patch H is the sum of the four-spin Heisenberg operators on all
tetrahedra.  Each tetrahedron operator satisfies
    H_tet = (S_tot^2 - 3)/2 >= -3/2,
because S_i^2 = 3/4 for each of the four sites and S_tot^2, a sum of
squares of Hermitian operators, is positive semidefinite.  Hence the
energy per site is at least (1/2)(-3/2) = -3/4 on every periodic
patch, and so in the thermodynamic limit.

Upper end: pair the four basis sites of each primitive cell as two
nearest-neighbour dimers and put a singlet on each dimer.  Each dimer
contributes -3/4, there is 1/2 dimer per site, and every inter-dimer
bond contributes 0 because a singlet has one-site reduced density
matrix I/2 (vanishing spin expectation) and the state is a product
over dimers.  This variational state has energy exactly -3/8 per
site, so e0 <= -3/8.

Everything below is exact rational (Fraction) or integer arithmetic:
the tetrahedron/bond counting on a 4x4x4-cell torus, the operator
identity H_tet + (3/2) I = (1/2) S_tot^2 with S_tot^2 written as an
explicit sum of Gram matrices, the singlet eigenvalue, and the
singlet reduced density matrix.  This reproduces the brief's
elementary bounds; it is explicitly not progress.
"""
import itertools
import json
from fractions import Fraction as F

L = 4  # primitive cells per direction on the counting torus


def sites():
    return [(a, b, c, s) for a in range(L) for b in range(L)
            for c in range(L) for s in range(4)]


def tetrahedra():
    """A-tetrahedron of each primitive cell (its four basis sites) and
    B-tetrahedron {(cell,0), (cell+e1,1), (cell+e2,2), (cell+e3,3)}.
    Together these are the corner-sharing tetrahedra of the pyrochlore
    lattice (midpoints of diamond-lattice bonds)."""
    tets = []
    for a in range(L):
        for b in range(L):
            for c in range(L):
                tets.append(tuple((a, b, c, s) for s in range(4)))
                tets.append(((a, b, c, 0),
                             ((a + 1) % L, b, c, 1),
                             (a, (b + 1) % L, c, 2),
                             (a, b, (c + 1) % L, 3)))
    return tets


def check_counting():
    ss = sites()
    tets = tetrahedra()
    assert len(ss) == 4 * L ** 3
    assert len(tets) == 2 * L ** 3
    bond_count = {}
    site_tet_count = {s: 0 for s in ss}
    for tet in tets:
        assert len(set(tet)) == 4
        for s in tet:
            site_tet_count[s] += 1
        for u, v in itertools.combinations(sorted(tet), 2):
            bond_count[(u, v)] = bond_count.get((u, v), 0) + 1
    # every bond in exactly one tetrahedron; 3 bonds per site
    assert all(n == 1 for n in bond_count.values())
    assert len(bond_count) == 3 * len(ss)
    # every site in exactly two tetrahedra, of degree 6
    assert all(n == 2 for n in site_tet_count.values())
    degree = {s: 0 for s in ss}
    for u, v in bond_count:
        degree[u] += 1
        degree[v] += 1
    assert all(d == 6 for d in degree.values())
    return F(len(tets), len(ss)), set(bond_count)  # tetrahedra per site


# --- exact spin-1/2 operator arithmetic (Fractions) ---

def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0]))
             for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(row) for row in zip(*A)]


def add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scale(c, A):
    return [[c * a for a in row] for row in A]


def site_op(op, i, n):
    """Operator `op` (2x2) acting on site i of n, identity elsewhere."""
    M = [[F(1)]]
    for k in range(n):
        M = kron(M, op if k == i else eye(2))
    return M


SZ = [[F(1, 2), F(0)], [F(0), F(-1, 2)]]
SP = [[F(0), F(1)], [F(0), F(0)]]          # S+
SM = [[F(0), F(0)], [F(1), F(0)]]          # S-
SX2 = [[F(0), F(1)], [F(1), F(0)]]         # 2 S^x
# 2 S^y = i * A with A real antisymmetric:
A_Y = [[F(0), F(-1)], [F(1), F(0)]]


def heisenberg_pair(i, j, n):
    """S_i . S_j = Sz_i Sz_j + (S+_i S-_j + S-_i S+_j)/2."""
    M = matmul(site_op(SZ, i, n), site_op(SZ, j, n))
    M = add(M, scale(F(1, 2), matmul(site_op(SP, i, n), site_op(SM, j, n))))
    M = add(M, scale(F(1, 2), matmul(site_op(SM, i, n), site_op(SP, j, n))))
    return M


def check_tetrahedron_bound():
    n = 4
    H = [[F(0)] * 16 for _ in range(16)]
    for i, j in itertools.combinations(range(n), 2):
        H = add(H, heisenberg_pair(i, j, n))
    # S_tot^2 = ( (2Sx_tot)^2 + (2Sy_tot)^2 + (2Sz_tot)^2 ) / 4 with
    # 2Sy_tot = i * A_tot, A_tot real antisymmetric, so
    # (2Sy_tot)^2 = A_tot^T A_tot.  Each term is a Gram matrix, hence
    # positive semidefinite; verify the identity exactly.
    def total(op):
        M = [[F(0)] * 16 for _ in range(16)]
        for i in range(n):
            M = add(M, site_op(op, i, n))
        return M
    Px = total(SX2)                    # 2 S^x_tot, symmetric
    Pz = total(scale(F(2), SZ))        # 2 S^z_tot, symmetric
    Ay = total(A_Y)                    # 2 S^y_tot = i Ay, Ay antisymmetric
    assert transpose(Px) == Px and transpose(Pz) == Pz
    assert transpose(Ay) == scale(F(-1), Ay)
    Stot2 = scale(F(1, 4), add(add(matmul(transpose(Px), Px),
                                    matmul(transpose(Ay), Ay)),
                                matmul(transpose(Pz), Pz)))
    # H_tet + (3/2) I = (1/2) S_tot^2  >= 0, so H_tet >= -3/2.
    lhs = add(H, scale(F(3, 2), eye(16)))
    assert lhs == scale(F(1, 2), Stot2)
    return F(-3, 2)


def check_singlet():
    H = heisenberg_pair(0, 1, 2)
    v = [F(0), F(1), F(-1), F(0)]      # unnormalised singlet
    Hv = [sum(H[i][k] * v[k] for k in range(4)) for i in range(4)]
    assert Hv == [F(-3, 4) * x for x in v]
    # coefficient matrix C (rows: site 0, cols: site 1), normalised
    # singlet has C = [[0, 1], [-1, 0]] / sqrt(2); rho_0 = C C^T / 2.
    C = [[F(0), F(1)], [F(-1), F(0)]]
    rho = scale(F(1, 2), matmul(C, transpose(C)))
    assert rho == scale(F(1, 2), eye(2))
    # vanishing spin expectation: tr(rho S^alpha) = 0 for alpha = x, z,
    # and tr(rho A_Y) = 0 gives alpha = y (S^y = i A_Y / 2).
    for op in (SX2, scale(F(2), SZ), A_Y):
        assert sum(matmul(rho, op)[i][i] for i in range(2)) == 0
    return F(-3, 4)


def check_dimer_covering(bonds):
    ss = sites()
    matching = []
    for a in range(L):
        for b in range(L):
            for c in range(L):
                matching.append(((a, b, c, 0), (a, b, c, 1)))
                matching.append(((a, b, c, 2), (a, b, c, 3)))
    covered = [s for pair in matching for s in pair]
    assert sorted(covered) == sorted(ss)          # each site once
    for u, v in matching:
        assert tuple(sorted((u, v))) in bonds     # nearest-neighbour
    return F(len(matching), len(ss))              # dimers per site = 1/2


def main():
    tets_per_site, bonds = check_counting()
    tet_min = check_tetrahedron_bound()
    singlet_energy = check_singlet()
    dimers_per_site = check_dimer_covering(bonds)
    lower = tets_per_site * tet_min
    upper = dimers_per_site * singlet_energy
    assert lower == F(-3, 4) and upper == F(-3, 8)
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()
