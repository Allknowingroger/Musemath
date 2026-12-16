"""Certified weak-focus computation for cubic-kolmogorov-hilbert-number.

Route B of the brief (small amplitude / Bautin).  The unperturbed system is
    x' = x p(x,y),  y' = y q(x,y),
    p = x^2 + 2xy - 2y^2 - 4x + y + 2,
    q = -2x^2 + 2xy + 2y^2 + 3x - 6y + 1,
with p, q quadratic, so this is a cubic Kolmogorov system.  At the
equilibrium (1,1) in the open first quadrant, with u = x-1, v = y-1,
    p = -v + (u^2 + 2uv - 2v^2),
    q =  u + (-2u^2 + 2uv + 2v^2),
hence
    u' = (1+u) p,   v' = (1+v) q,
whose linear part is the rotation (-v, u).

This program verifies, in exact rational arithmetic only:
  1. the shifted form above, by expanding p and q about (1,1);
  2. a Lyapunov function V = (u^2+v^2)/2 + V_3 + ... + V_10 (V_m
     homogeneous of degree m) with
         Vdot = (1/2)(u^2+v^2)^5 + O(r^11),
     i.e. focal values L_1 = L_2 = L_3 = 0 and L_4 = 1/2: a weak focus
     of order exactly 4 at (1,1).  The identity is checked coefficient
     by coefficient through degree 10 after V is constructed;
  3. the unfolding Jacobian.  Perturb by
         p -> t*u - v + (a u^2 + 2uv + c v^2),
         q -> u + (-2u^2 + 2uv + e v^2)
     (base t=0, a=1, c=-2, e=2; equilibrium (1,1) for all parameters,
     Jacobian [[t,-1],[1,0]] there, so L_0 = t/2).  Exact dual-number
     differentiation through the Lyapunov construction gives
     d(L_1,L_2,L_3)/d(a,c,e) with determinant -1/12, so the full
     Jacobian of (L_0,L_1,L_2,L_3) with respect to (t,a,c,e) is block
     triangular with determinant (1/2)(-1/12) = -1/24 != 0.

By the standard Bautin argument (route B of the brief), nearby
parameters therefore give 4 small-amplitude limit cycles around (1,1),
inside x>0, y>0 for small enough amplitude.  This is explicitly
non-progress against the record H_K(3) >= 6; the interval [4,4] is the
number of cycles certified by this computation, not a maximum.

Standard library only; exact Fractions throughout (dual numbers carry
an exact Fraction derivative alongside each value).
"""
import json
from fractions import Fraction as Fr
from math import comb


class D:
    """Dual number: exact value plus exact derivative."""
    __slots__ = ("v", "d")

    def __init__(self, v, d=Fr(0)):
        self.v = Fr(v)
        self.d = Fr(d)

    def __add__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, -self.d)

    def __sub__(self, o):
        return self + (-o if isinstance(o, D) else D(-o))

    def __rsub__(self, o):
        return D(o) + (-self)

    def __mul__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v * o.v, self.d * o.v + self.v * o.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v / o.v, (self.d * o.v - self.v * o.d) / o.v ** 2)


# Polynomials in (u, v) as dicts {(i, j): coefficient of u^i v^j}.
def padd(P, Q):
    R = dict(P)
    for k, val in Q.items():
        R[k] = R.get(k, D(0)) + val
    return {k: val for k, val in R.items() if val.v or val.d}


def pmul(P, Q):
    R = {}
    for (i, j), a in P.items():
        for (k, l), b in Q.items():
            key = (i + k, j + l)
            R[key] = R.get(key, D(0)) + a * b
    return {k: val for k, val in R.items() if val.v or val.d}


def pderiv(P, var):
    R = {}
    for (i, j), a in P.items():
        if var == 0 and i:
            R[(i - 1, j)] = a * i
        if var == 1 and j:
            R[(i, j - 1)] = a * j
    return R


def phomog(P, deg):
    return {k: val for k, val in P.items() if sum(k) == deg}


def solve_lin(A, b):
    """Exact Gaussian elimination over dual numbers (pivots by value)."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col].v)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and (M[r][col].v or M[r][col].d):
                fac = M[r][col]
                M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
    return [M[i][-1] for i in range(n)]


def lyapunov(coef):
    """coef = [a,b,c,d,e,f] duals for P2 = a u^2+b uv+c v^2,
    Q2 = d u^2+e uv+f v^2 in p = -v+P2, q = u+Q2.

    Returns (focals, V, F, G): focals L_1..L_4 as duals, the Lyapunov
    homogeneous components V[2..10], and the shifted vector field.
    """
    a, b, c, d, e, f = coef
    P2 = {(2, 0): a, (1, 1): b, (0, 2): c}
    Q2 = {(2, 0): d, (1, 1): e, (0, 2): f}
    one_u = {(0, 0): D(1), (1, 0): D(1)}
    one_v = {(0, 0): D(1), (0, 1): D(1)}
    F = pmul(one_u, padd({(0, 1): D(-1)}, P2))
    G = pmul(one_v, padd({(1, 0): D(1)}, Q2))
    V = {2: {(2, 0): D(Fr(1, 2)), (0, 2): D(Fr(1, 2))}}
    focals = []
    for deg in range(3, 11):
        expr = {}
        for Vm in V.values():
            expr = padd(expr, phomog(pmul(pderiv(Vm, 0), F), deg))
            expr = padd(expr, phomog(pmul(pderiv(Vm, 1), G), deg))
        mons = [(deg - i, i) for i in range(deg + 1)]
        rows, rhs = [], []
        for mon in mons:
            row = []
            for wm in mons:
                W = {wm: D(1)}
                DW = padd(pmul({(0, 1): D(-1)}, pderiv(W, 0)),
                          pmul({(1, 0): D(1)}, pderiv(W, 1)))
                row.append(DW.get(mon, D(0)))
            if deg % 2 == 0:
                i, j = mon
                row.append(D(-comb(deg // 2, i // 2))
                           if i % 2 == 0 and j % 2 == 0 else D(0))
            rows.append(row)
            rhs.append(-expr.get(mon, D(0)))
        if deg % 2 == 0:
            # Fix the radial kernel freedom: coefficient of u^deg is 0.
            rows.append([D(1)] + [D(0)] * (deg + 1))
            rhs.append(D(0))
        sol = solve_lin(rows, rhs)
        V[deg] = {mons[i]: sol[i] for i in range(deg + 1)
                  if sol[i].v or sol[i].d}
        if deg % 2 == 0:
            focals.append(sol[-1])
    return focals, V, F, G


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def main():
    # 1. Shifted form: expand p, q about (1,1) exactly.
    #    p = x^2+2xy-2y^2-4x+y+2, q = -2x^2+2xy+2y^2+3x-6y+1.
    def shift(poly):
        # substitute x = 1+u, y = 1+v
        out = {}
        for (i, j), coef in poly.items():
            term = {(0, 0): D(coef)}
            for _ in range(i):
                term = pmul(term, {(0, 0): D(1), (1, 0): D(1)})
            for _ in range(j):
                term = pmul(term, {(0, 0): D(1), (0, 1): D(1)})
            out = padd(out, term)
        return {k: val.v for k, val in out.items() if val.v}

    p_xy = {(2, 0): 1, (1, 1): 2, (0, 2): -2, (1, 0): -4, (0, 1): 1,
            (0, 0): 2}
    q_xy = {(2, 0): -2, (1, 1): 2, (0, 2): 2, (1, 0): 3, (0, 1): -6,
            (0, 0): 1}
    assert shift(p_xy) == {(0, 1): Fr(-1), (2, 0): Fr(1), (1, 1): Fr(2),
                           (0, 2): Fr(-2)}, shift(p_xy)
    assert shift(q_xy) == {(1, 0): Fr(1), (2, 0): Fr(-2), (1, 1): Fr(2),
                           (0, 2): Fr(2)}, shift(q_xy)
    print("shifted form verified: p = -v + u^2+2uv-2v^2, "
          "q = u -2u^2+2uv+2v^2 at equilibrium (1,1)")

    base = [1, 2, -2, -2, 2, 2]  # a,b,c,d,e,f

    # 2. Focal values and the Lyapunov identity through degree 10.
    focals, V, F, G = lyapunov([D(x) for x in base])
    vals = [z.v for z in focals]
    print("focal values L1..L4 =", [str(z) for z in vals])
    assert vals == [Fr(0), Fr(0), Fr(0), Fr(1, 2)], vals

    Vall = {}
    for Vm in V.values():
        Vall = padd(Vall, Vm)
    Vdot = padd(pmul(pderiv(Vall, 0), F), pmul(pderiv(Vall, 1), G))
    for deg in range(0, 11):
        part = {k: val.v for k, val in phomog(Vdot, deg).items() if val.v}
        if deg == 10:
            expect = {(10 - 2 * i, 2 * i): Fr(comb(5, i), 2)
                      for i in range(6)}
            assert part == expect, (deg, part)
        else:
            assert part == {}, (deg, part)
    print("Lyapunov identity verified: Vdot = (1/2)(u^2+v^2)^5 + O(r^11), "
          "weak focus of order exactly 4")

    # 3. Unfolding Jacobian via exact dual-number differentiation.
    cols = []
    for idx in (0, 2, 4):  # parameters a, c, e
        coef = [D(x, Fr(1) if i == idx else Fr(0))
                for i, x in enumerate(base)]
        f_der, _, _, _ = lyapunov(coef)
        cols.append([z.d for z in f_der[:3]])
    M = [[cols[j][i] for j in range(3)] for i in range(3)]
    print("d(L1,L2,L3)/d(a,c,e) =",
          [[str(x) for x in row] for row in M])
    sub = det3(M)
    print("subdeterminant =", sub, "; full Jacobian determinant "
          "(with L0 = t/2) =", sub / 2)
    assert sub == Fr(-1, 12), sub
    assert sub / 2 == Fr(-1, 24)

    print("Bautin: full-rank unfolding, 4 small-amplitude limit cycles "
          "near (1,1) in x>0,y>0 (non-progress vs record 6)")
    print(json.dumps({"interval": ["4", "4"]}))


if __name__ == "__main__":
    main()
