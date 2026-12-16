"""Certified enclosure for e0, triangular-lattice Heisenberg AFM.

H = sum over nearest-neighbour bonds S_i . S_j, spin 1/2, J = 1,
e0 = thermodynamic-limit ground-state energy per site.

Lower end -3/4 (own exact argument): on an L x L torus the upward
elementary triangles (one per site) partition the bond set: every
nearest-neighbour bond is an edge of exactly one upward triangle
(verified below by exact counting on a 6x6 torus; the same local
count holds for every L).  Hence H = sum over upward triangles of
H_tri, where H_tri is the three-bond triangle Hamiltonian.  For one
triangle, H_tri = (S_tot^2 - 9/4)/2 with S_tot the total spin, and
S_tot^2 >= 3/4 (total spin 1/2 or 3/2), so H_tri >= -3/4.  With one
triangle per site, E0(L)/L^2 >= -3/4 for every L, so e0 >= -3/4.
Below, the matrix identity and the bound S_tot^2 >= 3/4 are checked
in exact rational arithmetic (the latter by an exact rational
LDL^T decomposition of S_tot^2 - (3/4) I with nonnegative pivots).

Upper end -3/8 (own exact argument): the triangular lattice is
3-colourable (verified below: neighbours always have different
colours).  Take the product state in which every spin is the
coherent state pointing along one of three coplanar unit vectors
n_A, n_B, n_C at mutual 120 degrees, according to its colour.
Then <S_i> = n_{colour(i)}/2, and for every bond (whose endpoints
have different colours) factorisation gives
<S_i . S_j> = (n_a . n_b)/4 = (cos 120 degrees)/4 = -1/8.
There are 3 bonds per site, so this state has energy per site
exactly 3 * (-1/8) = -3/8 on every torus with L divisible by 3,
hence e0 <= -3/8 by the variational principle.

Honest caveat: explicitly NOT progress.  The brief records known
bounds -0.64135 <= e0 <= -0.51804 and progress as a lower end
>= -0.60 or an upper end <= -0.53; [-3/4, -3/8] is far weaker at
both ends and merely encloses e0 by elementary arguments.
"""
from fractions import Fraction
import itertools
import json


def kron(a, b):
    return [[a[i][j] * b[k][l] for j in range(len(a[0]))
             for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def matadd(a, b, scale=Fraction(1)):
    return [[a[i][j] + scale * b[i][j] for j in range(len(a[0]))]
            for i in range(len(a))]


# Spin-1/2 operators with complex entries as (re, im) Fraction pairs.
F = Fraction
half = F(1, 2)
SX = [[(F(0), F(0)), (half, F(0))], [(half, F(0)), (F(0), F(0))]]
SY = [[(F(0), F(0)), (F(0), -half)], [(F(0), half), (F(0), F(0))]]
SZ = [[(half, F(0)), (F(0), F(0))], [(F(0), F(0)), (-half, F(0))]]
ID2 = [[(F(1), F(0)), (F(0), F(0))], [(F(0), F(0)), (F(1), F(0))]]
SPIN = [SX, SY, SZ]


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def ckron(a, b):
    return [[cmul(a[i][j], b[k][l]) for j in range(len(a[0]))
             for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def cmatmul(a, b):
    out = []
    for i in range(len(a)):
        row = []
        for j in range(len(b[0])):
            acc = (F(0), F(0))
            for k in range(len(b)):
                acc = cadd(acc, cmul(a[i][k], b[k][j]))
            row.append(acc)
        out.append(row)
    return out


def site_op(site, comp, n=3):
    m = [[(F(1), F(0))]]
    for k in range(n):
        m = ckron(m, SPIN[comp] if k == site else ID2)
    return m


def check_triangle_bound():
    dim = 8
    zero = [[(F(0), F(0))] * dim for _ in range(dim)]
    h_tri = [row[:] for row in zero]
    for i, j in [(0, 1), (1, 2), (0, 2)]:
        for a in range(3):
            prod = cmatmul(site_op(i, a), site_op(j, a))
            h_tri = [[cadd(h_tri[r][c], prod[r][c]) for c in range(dim)]
                     for r in range(dim)]
    # S_tot^2
    s_tot = []
    for a in range(3):
        acc = [row[:] for row in zero]
        for i in range(3):
            op = site_op(i, a)
            acc = [[cadd(acc[r][c], op[r][c]) for c in range(dim)]
                   for r in range(dim)]
        s_tot.append(acc)
    s2 = [row[:] for row in zero]
    for a in range(3):
        prod = cmatmul(s_tot[a], s_tot[a])
        s2 = [[cadd(s2[r][c], prod[r][c]) for c in range(dim)]
              for r in range(dim)]
    # Identity H_tri = (S_tot^2 - 9/4 I)/2, exact.
    for r in range(dim):
        for c in range(dim):
            rhs = (s2[r][c][0] / 2, s2[r][c][1] / 2)
            if r == c:
                rhs = (rhs[0] - F(9, 8), rhs[1])
            assert h_tri[r][c] == rhs
    # S_tot^2 - 3/4 I is positive semidefinite: it is real symmetric
    # (imaginary parts vanish), and an exact rational LDL^T
    # decomposition with symmetric pivoting has pivots >= 0.
    a = [[s2[r][c][0] - (F(3, 4) if r == c else F(0))
          for c in range(dim)] for r in range(dim)]
    assert all(s2[r][c][1] == 0 for r in range(dim) for c in range(dim))
    assert all(a[r][c] == a[c][r] for r in range(dim) for c in range(dim))
    idx = list(range(dim))
    for col in range(dim):
        # pivot on the largest remaining diagonal entry
        piv = max(range(col, dim), key=lambda r: a[idx[r]][idx[r]])
        idx[col], idx[piv] = idx[piv], idx[col]
        d = a[idx[col]][idx[col]]
        assert d >= 0, "negative pivot: S_tot^2 < 3/4 somewhere"
        if d == 0:
            # remaining block must vanish on this row/column
            assert all(a[idx[col]][idx[r]] == 0 for r in range(col, dim))
            continue
        for r in range(col + 1, dim):
            factor = a[idx[r]][idx[col]] / d
            for c in range(col, dim):
                a[idx[r]][idx[c]] -= factor * a[idx[col]][idx[c]]
    return F(-3, 4)


def check_counting_and_colouring():
    L = 6
    sites = [(x, y) for x in range(L) for y in range(L)]
    # nearest-neighbour offsets of the triangular lattice
    offsets = [(1, 0), (0, 1), (-1, 1)]
    bonds = set()
    for x, y in sites:
        for dx, dy in offsets:
            u = (x, y)
            v = ((x + dx) % L, (y + dy) % L)
            bonds.add(frozenset((u, v)))
    assert len(bonds) == 3 * L * L  # 3 bonds per site
    # upward triangles: {(x,y), (x+1,y), (x,y+1)}, one per site
    tri_bonds = []
    for x, y in sites:
        tri = [(x, y), ((x + 1) % L, y), (x, (y + 1) % L)]
        for u, v in itertools.combinations(tri, 2):
            tri_bonds.append(frozenset((u, v)))
    assert len(tri_bonds) == 3 * L * L
    assert sorted(map(sorted, tri_bonds)) == sorted(map(sorted, bonds)), \
        "upward triangles do not partition the bond set"
    # 3-colouring: colour(x, y) = (x + 2y) mod 3; neighbours differ
    def colour(p):
        return (p[0] + 2 * p[1]) % 3
    for bond in bonds:
        u, v = tuple(bond)
        assert colour(u) != colour(v)
    return F(3)  # bonds per site


def main():
    lo = check_triangle_bound()
    bonds_per_site = check_counting_and_colouring()
    # bond energy of the 120-degree product state: cos(120 deg)/4
    bond_energy = F(-1, 2) / 4
    assert bond_energy == F(-1, 8)
    hi = bonds_per_site * bond_energy
    assert hi == F(-3, 8)
    assert lo < hi
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
