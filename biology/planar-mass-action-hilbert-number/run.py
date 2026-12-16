"""Certified weak-focus computation for planar-mass-action-hilbert-number.

The unperturbed quadratic system is
    x' = f(x,y) = 3x^2 - 4xy + y^2 - 2x + y + 1,
    y' = g(x,y) = x^2 - 2xy + 5y^2 + x - 8y + 3.
It lies in S_2 (order at most 2): every monomial with a negative
coefficient in f (-4xy, -2x) is divisible by x, and every monomial
with a negative coefficient in g (-2xy, -8y) is divisible by y.
Moreover the sign-constrained coefficients are strictly positive
(f: y^2, y, constant coefficients 1, 1, 1; g: x^2, x, constant
coefficients 1, 1, 3), so all sufficiently small coefficient
perturbations remain in S_2.

At the equilibrium (1,1) in the open first quadrant, with
u = x-1, v = y-1,
    u' = -v + 3u^2 - 4uv + v^2,
    v' =  u + u^2 - 2uv + 5v^2,
whose linear part is the rotation (-v, u).

This program verifies, in exact rational arithmetic only:
  1. the S_2 sign condition, the equilibrium, and the shifted form
     above, by exact expansion about (1,1);
  2. a Lyapunov function V = (u^2+v^2)/2 + V_3 + ... + V_6
     (V_m homogeneous of degree m) with
         Vdot = (166/3)(u^2+v^2)^3 + O(r^7),
     i.e. focal values L_1 = 0 and L_2 = 166/3: a weak focus of
     order exactly 2 at (1,1).  The identity is checked coefficient
     by coefficient through degree 6 after V is constructed;
  3. the unfolding Jacobian.  Perturb within S_2 by
         f -> f + t(x-1) + s(x-1)^2,   g unchanged
     (base t = s = 0).  The equilibrium (1,1) persists for all
     parameters, with Jacobian [[t,-1],[1,0]] there, so L_0 = t/2
     and s does not affect L_0.  In shifted coordinates the
     perturbation is u' -> u' + t*u + s*u^2.  Exact dual-number
     differentiation through the Lyapunov construction gives
     dL_1/ds = -3/4 at the base point, so the Jacobian of
     (L_0, L_1) with respect to (t, s) is block triangular with
     determinant (1/2)(-3/4) = -3/8 != 0.  For small (t,s) the
     perturbed system remains in S_2, since the sign-constrained
     coefficients above are strictly positive at the base point
     (the constant term of f becomes 1 - t + s).

By the standard Bautin argument, nearby parameters in S_2 therefore
give 2 small-amplitude limit cycles around (1,1), inside x>0, y>0
for small enough amplitude.  This is explicitly non-progress: the
brief records S(2) >= 3 and progress means N >= 4; the interval
[2,2] is the number of cycles certified by this computation, not a
maximum.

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


def lyapunov(a):
    """a is a dual for the coefficient of u^2 in
    u' = -v + a u^2 - 4uv + v^2,  v' = u + u^2 - 2uv + 5v^2
    (base a = 3; the unfolding parameter s enters as a = 3 + s).

    Returns (focals, V, F, G): focals L_1, L_2 as duals, the Lyapunov
    homogeneous components V[2..6], and the shifted vector field.
    """
    F = {(0, 1): D(-1), (2, 0): a, (1, 1): D(-4), (0, 2): D(1)}
    G = {(1, 0): D(1), (2, 0): D(1), (1, 1): D(-2), (0, 2): D(5)}
    V = {2: {(2, 0): D(Fr(1, 2)), (0, 2): D(Fr(1, 2))}}
    focals = []
    for deg in range(3, 7):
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


def main():
    # 1. S_2 sign condition, equilibrium, shifted form (exact expansion).
    f_xy = {(2, 0): 3, (1, 1): -4, (0, 2): 1, (1, 0): -2, (0, 1): 1,
            (0, 0): 1}
    g_xy = {(2, 0): 1, (1, 1): -2, (0, 2): 5, (1, 0): 1, (0, 1): -8,
            (0, 0): 3}
    # Negative monomials in f divisible by x (i >= 1); in g by y (j >= 1).
    assert all(i >= 1 for (i, j), c in f_xy.items() if c < 0)
    assert all(j >= 1 for (i, j), c in g_xy.items() if c < 0)
    # Sign-constrained coefficients strictly positive (open condition).
    assert f_xy[(0, 2)] > 0 and f_xy[(0, 1)] > 0 and f_xy[(0, 0)] > 0
    assert g_xy[(2, 0)] > 0 and g_xy[(1, 0)] > 0 and g_xy[(0, 0)] > 0
    # Degree at most 2.
    assert all(i + j <= 2 for i, j in list(f_xy) + list(g_xy))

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

    F_shift = shift(f_xy)
    G_shift = shift(g_xy)
    assert F_shift == {(0, 1): Fr(-1), (2, 0): Fr(3), (1, 1): Fr(-4),
                       (0, 2): Fr(1)}, F_shift
    assert G_shift == {(1, 0): Fr(1), (2, 0): Fr(1), (1, 1): Fr(-2),
                       (0, 2): Fr(5)}, G_shift
    # No constant term: (1,1) is an equilibrium; linear part (-v, u).

    # 2. Focal values, with dual derivative in s (a = 3 + s).
    focals, V, F, G = lyapunov(D(3, 1))
    L1, L2 = focals
    assert L1.v == 0, L1.v
    assert L2.v == Fr(166, 3), L2.v
    # 3. Unfolding derivative.
    assert L1.d == Fr(-3, 4), L1.d

    # Verify Vdot = (166/3)(u^2+v^2)^3 through degree 6, coefficientwise
    # (values only; the s-derivative is carried separately above).
    Vdot = {}
    for Vm in V.values():
        Vdot = padd(Vdot, pmul(pderiv(Vm, 0), F))
        Vdot = padd(Vdot, pmul(pderiv(Vm, 1), G))
    for deg in range(3, 7):
        got = {k: val.v for k, val in phomog(Vdot, deg).items() if val.v}
        if deg == 6:
            want = {(6, 0): Fr(166, 3), (4, 2): Fr(166), (2, 4): Fr(166),
                    (0, 6): Fr(166, 3)}
        else:
            want = {}
        assert got == want, (deg, got, want)

    print(json.dumps({"interval": ["2", "2"]}))


if __name__ == "__main__":
    main()
