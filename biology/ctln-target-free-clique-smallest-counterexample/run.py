"""Exact rational verification of a 6-neuron CTLN counterexample.

Graph: row i of MASKS lists, as bits j, the vertices j with an edge j -> i.
Parameters: epsilon = 1/100, delta = 29/2500 (so delta = 29*epsilon/25),
theta = 1.  The support is all six vertices; the graph has 19 of the 30
possible directed edges, so the support is not a clique (hence not a
target-free clique).

All arithmetic is exact (fractions.Fraction); no floats are used.
The program checks, exactly:
  1. legality: delta > 0 and 0 < epsilon < delta/(1+delta);
  2. the fixed point x solving (I - W) x = 1 has every coordinate > 0
     (full support, so there are no off-support inequalities);
  3. linear stability: every Hurwitz determinant of the characteristic
     polynomial of -I + W is > 0 (Routh-Hurwitz criterion), so every
     eigenvalue has negative real part;
  4. the support is not a clique.
This certifies a counterexample with 6 neurons, i.e. the minimal number
of neurons is at most 6.  The lower bound 5 is the known theorem, stated
in the problem brief, that supports of size at most 4 are always
target-free cliques; it is not reproved here.  Hence the interval [5, 6].

Disclosure: this is NOT progress on the stated quantity.  Open pull
requests on this problem already certify [6, 6] (and standard-parameter
examples); this file is an independent exact re-check of the 6-neuron
upper bound only, prepared duplicate-disclosed.
"""
import json
from fractions import Fraction as F

MASKS = [52, 21, 57, 7, 45, 18]
EPS = F(1, 100)
DELTA = F(29, 2500)


def solve(mat, rhs):
    n = len(mat)
    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        piv = a[c][c]
        a[c] = [v / piv for v in a[c]]
        for r in range(n):
            if r != c and a[r][c]:
                f = a[r][c]
                a[r] = [v - f * w for v, w in zip(a[r], a[c])]
    return [a[i][n] for i in range(n)]


def charpoly(mat):
    """Coefficients c1..cn of lambda^n + c1 lambda^(n-1) + ... + cn,
    by the Faddeev-LeVerrier recursion in exact arithmetic."""
    n = len(mat)
    mk = [[F(0)] * n for _ in range(n)]
    coeffs = []
    for k in range(1, n + 1):
        if k == 1:
            b = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
        else:
            b = [[mk[i][j] + (coeffs[-1] if i == j else F(0))
                  for j in range(n)] for i in range(n)]
        mk = [[sum(mat[i][t] * b[t][j] for t in range(n))
               for j in range(n)] for i in range(n)]
        coeffs.append(-sum(mk[i][i] for i in range(n)) / k)
    return coeffs


def determinant(mat):
    n = len(mat)
    a = [row[:] for row in mat]
    det = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            det = -det
        det *= a[c][c]
        piv = a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / piv
            a[r] = [v - f * w for v, w in zip(a[r], a[c])]
    return det


def hurwitz_determinants(coeffs):
    n = len(coeffs)
    a = [F(1)] + coeffs

    def coeff(i):
        return a[i] if 0 <= i <= n else F(0)

    return [determinant([[coeff(2 * j - i + 1) for j in range(k)]
                          for i in range(k)])
            for k in range(1, n + 1)]


def main():
    n = len(MASKS)
    assert DELTA > 0 and 0 < EPS < DELTA / (1 + DELTA), "illegal parameters"
    w = [[F(0) if i == j else (-1 + EPS if MASKS[i] >> j & 1 else -1 - DELTA)
          for j in range(n)] for i in range(n)]
    edges = sum(bin(m).count("1") for m in MASKS)
    assert edges < n * (n - 1), "support is a clique"
    m = [[(F(1) if i == j else F(0)) - w[i][j] for j in range(n)]
         for i in range(n)]
    x = solve(m, [F(1)] * n)
    assert all(v > 0 for v in x), "fixed point not strictly positive"
    # residual check, exact
    for i in range(n):
        assert sum(m[i][j] * x[j] for j in range(n)) == 1
    s = [[-m[i][j] for j in range(n)] for i in range(n)]  # -I + W
    coeffs = charpoly(s)
    dets = hurwitz_determinants(coeffs)
    assert all(d > 0 for d in dets), "not Hurwitz stable"
    print("graph row masks (bit j of row i set iff j -> i):", MASKS)
    print("epsilon =", EPS, " delta =", DELTA, " theta = 1")
    print("edges:", edges, "of", n * (n - 1), "(support is not a clique)")
    print("fixed point x =", [str(v) for v in x])
    print("char. poly. of -I+W: lambda^6 +", " + ".join(
        f"({c})*lambda^{5 - i}" for i, c in enumerate(coeffs)))
    print("Hurwitz determinants =", [str(d) for d in dets])
    print("all checks exact and strict: legal, x > 0, Hurwitz > 0, non-clique")
    print(json.dumps({"interval": ["5", "6"]}))


if __name__ == "__main__":
    main()
