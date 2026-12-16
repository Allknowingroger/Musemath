"""Certified enclosure for epsilon_0, square-lattice Heisenberg AFM.

H = sum over nearest-neighbour bonds S_i . S_j, spin 1/2, J = 1,
epsilon_0 = thermodynamic-limit ground-state energy per site.

Lower end -3/4 (Anderson star bound, verified exactly below):
H = (1/2) sum_i H_star(i), where H_star(i) = S_i . (sum of the four
neighbour spins), because every bond lies in exactly two stars
(verified by exact counting on a 6x6 torus; the same local count
holds for every L).  The five-spin star operator satisfies
H_star >= -3/2, checked below by an exact rational LDL^T
decomposition of H_star + (3/2) I (built in the z basis, where
S_i . S_j = Sz_i Sz_j + (1/2)(S+_i S-_j + S-_i S+_j) has rational
entries) with nonnegative pivots.  With one star per site,
E0(L)/L^2 >= (1/2)(-3/2) = -3/4 for every L, so epsilon_0 >= -3/4.

Upper end -13/24 (explicit variational state, exact energy):
tile the lattice by horizontal dimers and put on each dimer the
state a|up_even down_odd> - b|down_even up_odd>, where even/odd is
the sublattice parity x+y and a > b > 0, a^2 + b^2 = 1, 2ab = 1/3
(such a, b exist: a^2, b^2 are the roots of t^2 - t + 1/36, whose
discriminant 8/9 > 0 and whose roots lie in (0, 1)).
  * Intra-dimer bond: in the {|ud>, |du>} block S_i . S_j has
    diagonal -1/4 and off-diagonal 1/2, so the expectation is
    -1/4 - ab = -1/4 - 1/6 = -5/12.
  * Inter-dimer bond: the state is a product over dimers and
    <S_i> = (0, 0, (-1)^(x+y) d/2) with d = a^2 - b^2, so for a
    bond joining opposite sublattices the expectation factorises
    to -d^2/4.  Here d^2 = (a^2+b^2)^2 - 4a^2 b^2 = 1 - 1/9 = 8/9,
    giving -2/9 per inter-dimer bond.
There are 1/2 intra-dimer and 3/2 inter-dimer bonds per site
(verified by exact counting on a 6x6 torus; the same holds on
every even torus and in the infinite lattice), so the energy per
site is exactly (1/2)(-5/12) + (3/2)(-2/9) = -13/24, and
epsilon_0 <= -13/24 by the variational principle.  This improves
the elementary Neel upper end -1/2 but nothing more.

Honest caveat: explicitly NOT progress.  The brief's progress bars
are a rigorous upper end below -0.668047 or a rigorous lower end
above -0.68 (goal: width 10^-3); [-3/4, -13/24] is far weaker at
both ends and merely encloses epsilon_0 elementarily.
"""
from fractions import Fraction
import json

F = Fraction


def check_star_bound():
    # Five spins: centre 0, neighbours 1..4.  Basis: bitmask of up spins.
    n = 5
    dim = 1 << n
    h = [[F(0)] * dim for _ in range(dim)]
    for mask in range(dim):
        for j in range(1, n):
            si = F(1, 2) if (mask >> 0) & 1 else F(-1, 2)
            sj = F(1, 2) if (mask >> j) & 1 else F(-1, 2)
            h[mask][mask] += si * sj
            if ((mask >> 0) & 1) != ((mask >> j) & 1):
                flipped = mask ^ (1 << 0) ^ (1 << j)
                h[flipped][mask] += F(1, 2)
    assert all(h[r][c] == h[c][r] for r in range(dim) for c in range(dim))
    # H_star + (3/2) I >= 0 by exact rational LDL^T with symmetric
    # pivoting on the largest remaining diagonal entry.
    a = [[h[r][c] + (F(3, 2) if r == c else F(0)) for c in range(dim)]
         for r in range(dim)]
    idx = list(range(dim))
    for col in range(dim):
        piv = max(range(col, dim), key=lambda r: a[idx[r]][idx[r]])
        idx[col], idx[piv] = idx[piv], idx[col]
        d = a[idx[col]][idx[col]]
        assert d >= 0, "negative pivot: H_star < -3/2 somewhere"
        if d == 0:
            assert all(a[idx[col]][idx[r]] == 0 for r in range(col, dim))
            continue
        for r in range(col + 1, dim):
            factor = a[idx[r]][idx[col]] / d
            if factor:
                for c in range(col, dim):
                    a[idx[r]][idx[c]] -= factor * a[idx[col]][idx[c]]
    return F(-3, 2)


def check_counting():
    L = 6
    sites = [(x, y) for x in range(L) for y in range(L)]
    bonds = set()
    for x, y in sites:
        for dx, dy in [(1, 0), (0, 1)]:
            bonds.add(frozenset(((x, y), ((x + dx) % L, (y + dy) % L))))
    assert len(bonds) == 2 * L * L  # 2 bonds per site
    # every bond lies in exactly two stars (centred at its endpoints,
    # and at no other site, since stars reach only nearest neighbours)
    star_bonds = []
    for x, y in sites:
        for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            star_bonds.append(frozenset(((x, y),
                                         ((x + dx) % L, (y + dy) % L))))
    assert len(star_bonds) == 4 * L * L
    from collections import Counter
    counts = Counter(star_bonds)
    assert set(counts) == bonds and all(v == 2 for v in counts.values())
    # horizontal dimer tiling: intra- vs inter-dimer bonds
    def dimer_id(p):
        x, y = p
        return (x // 2, y)
    intra = [b for b in bonds
             if dimer_id(tuple(b)[0]) == dimer_id(tuple(b)[1])]
    inter = [b for b in bonds if b not in intra]
    assert len(intra) == L * L // 2       # 1/2 intra bond per site
    assert len(inter) == 3 * L * L // 2   # 3/2 inter bonds per site
    # every bond joins opposite sublattices
    for bond in bonds:
        (x1, y1), (x2, y2) = tuple(bond)
        assert (x1 + y1) % 2 != (x2 + y2) % 2
    return F(1, 2), F(3, 2)


def main():
    star_min = check_star_bound()
    lo = star_min / 2
    assert lo == F(-3, 4)
    intra_per_site, inter_per_site = check_counting()
    # variational parameters: a^2 + b^2 = 1, 2ab = 1/3
    ab = F(1, 6)
    disc = 1 - 4 * (ab * ab)  # (a^2 - b^2)^2, also discriminant of t^2-t+1/36
    assert disc == F(8, 9) and disc > 0
    intra_energy = F(-1, 4) - ab
    assert intra_energy == F(-5, 12)
    inter_energy = -disc / 4
    assert inter_energy == F(-2, 9)
    hi = intra_per_site * intra_energy + inter_per_site * inter_energy
    assert hi == F(-13, 24)
    assert lo < hi
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
