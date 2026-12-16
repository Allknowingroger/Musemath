"""Certified enclosure for e0, kagome-lattice Heisenberg AFM.

H = sum over nearest-neighbour bonds S_i . S_j, spin 1/2, J = 1,
e0 = thermodynamic-limit ground-state energy per site.

Lower end -1/2 (triangle decomposition, verified exactly below):
every kagome bond lies in exactly one elementary triangle, and
there are 2/3 triangles per site (both counted exactly on a
4x4-cell torus, 48 sites, 96 bonds, 32 triangles; the same local
count holds for every L).  Hence H = sum over triangles H_tri,
where H_tri is the three-spin Heisenberg operator on that
triangle.  H_tri >= -3/4, checked below by an exact rational
LDL^T decomposition of H_tri + (3/4) I in the z basis (where
S_i . S_j = Sz_i Sz_j + (1/2)(S+_i S-_j + S-_i S+_j) has rational
entries) with nonnegative pivots.  Therefore
E0(L)/(3L^2) >= (2/3)(-3/4) = -1/2 for every L, so e0 >= -1/2.

Upper end -3/8 (singlet-covering variational state, exact energy):
an explicit perfect matching of the 4x4-cell torus by
nearest-neighbour dimers is found by exact backtracking below and
verified to cover every site exactly once; extended periodically
with period 4 cells in both lattice directions it is a
nearest-neighbour dimer covering of the infinite kagome lattice.
Put a singlet on each dimer.  The singlet expectation of
S_i . S_j on a dimer is exactly -3/4 (verified below with the
rational vector (0,1,-1,0) representing |up down> - |down up>),
and the one-site reduced density matrix of a singlet is exactly
I/2 (verified below), so <S_i> = 0 and every inter-dimer bond,
whose expectation factorises over the product state, contributes
exactly 0.  With 1/2 dimer per site the energy per site is
exactly (1/2)(-3/4) = -3/8, so e0 <= -3/8 by the variational
principle.

Honest caveat: explicitly NOT progress.  These are the brief's
elementary bounds; the progress bars are a rigorous lower end
above -0.454976 or a rigorous upper end below -0.4332.
[-1/2, -3/8] merely reproduces the elementary enclosure exactly.
"""
from fractions import Fraction
import json
from collections import Counter

F = Fraction
L = 4  # unit cells in each lattice direction; 3L^2 = 48 sites


def sites():
    return [(s, x, y) for s in "ABC" for x in range(L) for y in range(L)]


def bonds():
    """Nearest-neighbour bonds of the kagome torus.

    Sublattices A, B, C in each cell (x, y).  Bonds:
      A(x,y)-B(x,y), A(x,y)-B(x-1,y),
      A(x,y)-C(x,y), A(x,y)-C(x,y-1),
      B(x,y)-C(x,y), B(x,y)-C(x+1,y-1).
    """
    out = set()
    for x in range(L):
        for y in range(L):
            pairs = [
                (("A", x, y), ("B", x, y)),
                (("A", x, y), ("B", (x - 1) % L, y)),
                (("A", x, y), ("C", x, y)),
                (("A", x, y), ("C", x, (y - 1) % L)),
                (("B", x, y), ("C", x, y)),
                (("B", x, y), ("C", (x + 1) % L, (y - 1) % L)),
            ]
            for u, v in pairs:
                out.add(frozenset((u, v)))
    return out


def triangles():
    """Up triangles A(x,y)B(x,y)C(x,y) and down triangles
    B(x,y)A(x+1,y)C(x+1,y-1), two per unit cell."""
    out = []
    for x in range(L):
        for y in range(L):
            out.append((("A", x, y), ("B", x, y), ("C", x, y)))
            out.append((("B", x, y), ("A", (x + 1) % L, y),
                        ("C", (x + 1) % L, (y - 1) % L)))
    return out


def check_counting():
    ss, bb, tt = sites(), bonds(), triangles()
    assert len(ss) == 3 * L * L
    assert len(bb) == 6 * L * L            # 2 bonds per site
    assert len(tt) == 2 * L * L            # 2/3 triangles per site
    # every site has exactly four neighbours
    deg = Counter()
    for bond in bb:
        for site in bond:
            deg[site] += 1
    assert all(deg[s] == 4 for s in ss)
    # every bond lies in exactly one triangle, and every triangle
    # side is a bond
    tri_bonds = []
    for tri in tt:
        for i in range(3):
            tri_bonds.append(frozenset((tri[i], tri[(i + 1) % 3])))
    counts = Counter(tri_bonds)
    assert set(counts) == bb and all(v == 1 for v in counts.values())
    return F(len(tt), len(ss))             # triangles per site = 2/3


def heisenberg_matrix(n, pairs):
    """Exact rational matrix of sum_{(i,j)} S_i . S_j in z basis."""
    dim = 1 << n
    h = [[F(0)] * dim for _ in range(dim)]
    for mask in range(dim):
        for i, j in pairs:
            si = F(1, 2) if (mask >> i) & 1 else F(-1, 2)
            sj = F(1, 2) if (mask >> j) & 1 else F(-1, 2)
            h[mask][mask] += si * sj
            if ((mask >> i) & 1) != ((mask >> j) & 1):
                h[mask ^ (1 << i) ^ (1 << j)][mask] += F(1, 2)
    assert all(h[r][c] == h[c][r] for r in range(dim) for c in range(dim))
    return h


def check_psd(h, shift):
    """Exact rational LDL^T check that h + shift*I is PSD."""
    dim = len(h)
    a = [[h[r][c] + (shift if r == c else F(0)) for c in range(dim)]
         for r in range(dim)]
    idx = list(range(dim))
    for col in range(dim):
        piv = max(range(col, dim), key=lambda r: a[idx[r]][idx[r]])
        idx[col], idx[piv] = idx[piv], idx[col]
        d = a[idx[col]][idx[col]]
        assert d >= 0, "negative pivot"
        if d == 0:
            assert all(a[idx[col]][idx[r]] == 0 for r in range(col, dim))
            continue
        for r in range(col + 1, dim):
            factor = a[idx[r]][idx[col]] / d
            if factor:
                for c in range(col, dim):
                    a[idx[r]][idx[c]] -= factor * a[idx[col]][idx[c]]


def check_triangle_bound():
    h = heisenberg_matrix(3, [(0, 1), (1, 2), (2, 0)])
    check_psd(h, F(3, 4))                  # H_tri >= -3/4
    return F(-3, 4)


def check_singlet():
    # v = |up down> - |down up> in basis (uu, ud, du, dd) with
    # bit i = spin of site i up; masks: ud = 01, du = 10.
    v = [F(0), F(1), F(-1), F(0)]
    h = heisenberg_matrix(2, [(0, 1)])
    hv = [sum(h[r][c] * v[c] for c in range(4)) for r in range(4)]
    assert hv == [F(-3, 4) * x for x in v]  # singlet eigenvalue -3/4
    # one-site reduced density matrix of v/sqrt(2) is exactly I/2,
    # so <S_i> = 0 on each site of a singlet
    rho = [[F(0)] * 2 for _ in range(2)]
    for mask in range(4):
        for mask2 in range(4):
            if (mask >> 1) == (mask2 >> 1):  # trace out site 1
                rho[mask & 1][mask2 & 1] += v[mask] * v[mask2] / 2
    assert rho == [[F(1, 2), F(0)], [F(0), F(1, 2)]]
    return F(-3, 4)


def check_dimer_covering():
    ss, bb = sites(), bonds()
    neighbours = {s: [] for s in ss}
    for bond in bb:
        u, v = tuple(bond)
        neighbours[u].append(v)
        neighbours[v].append(u)
    uncovered = set(ss)
    matching = []

    def search():
        if not uncovered:
            return True
        u = min(uncovered)
        for v in sorted(neighbours[u]):
            if v in uncovered:
                uncovered.discard(u)
                uncovered.discard(v)
                matching.append(frozenset((u, v)))
                if search():
                    return True
                matching.pop()
                uncovered.add(u)
                uncovered.add(v)
        return False

    assert search(), "no perfect matching found"
    covered = [s for bond in matching for s in bond]
    assert sorted(covered) == sorted(ss)   # each site exactly once
    assert all(bond in bb for bond in matching)
    return F(len(matching), len(ss))       # dimers per site = 1/2


def main():
    tri_per_site = check_counting()
    tri_min = check_triangle_bound()
    singlet_energy = check_singlet()
    dimers_per_site = check_dimer_covering()
    lower = tri_per_site * tri_min
    upper = dimers_per_site * singlet_energy
    assert lower == F(-1, 2) and upper == F(-3, 8)
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()
