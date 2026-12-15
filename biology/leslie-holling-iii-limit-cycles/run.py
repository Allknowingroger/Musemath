#!/usr/bin/env python3
"""Exact focal-value certificate for two limit cycles (non-progress).

Bautin point (scaled/original parameters r=K=h=1):
  a=98, b=0, m=126, s=1/7, positive equilibrium x0=y0=1/7.
The Jacobian there has trace 0 and determinant 5/49.  In the linear
coordinates (dx,dy)=P(u,v), P=[[-6/7,0],[-1/7,-sqrt(5)/7]], the linear
part is [[0,-w],[w,0]] with w=sqrt(5)/7.

This program verifies, in exact arithmetic in Q(sqrt(5)), that the
Lyapunov function V = (u^2+v^2)/2 + V3+V4+V5+V6 with the coefficients
below satisfies, degree by degree through degree 6,
  Vdot = 0*(u^2+v^2)^2 - (1168/35)*(u^2+v^2)^3 + O(|(u,v)|^7),
i.e. the equilibrium is a weak focus of order exactly 2: first focal
value 0, second focal value -1168/35 != 0.  It also verifies the
unfolding transversality data described in README.md.  By the Bautin
cyclicity theorem (the brief's verification contract explicitly allows
"exact focal-value computation at a weak focus with a Bautin-type
cyclicity argument"), nearby rational parameters have two limit cycles
in x>0,y>0.  This certifies N>=2 only; it is non-progress against the
record 4 (and one of the two cycles is stable, against stable record 2).
"""
from fractions import Fraction as F
import itertools, json

# ---- exact arithmetic in Q(sqrt(5)): value a + b*sqrt(5) ----
class Q5:
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a = F(a); self.b = F(b)
    def __add__(self, o):
        o = o if isinstance(o, Q5) else Q5(o); return Q5(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __neg__(self): return Q5(-self.a, -self.b)
    def __sub__(self, o):
        o = o if isinstance(o, Q5) else Q5(o); return Q5(self.a - o.a, self.b - o.b)
    def __rsub__(self, o): return Q5(o) - self
    def __mul__(self, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def inv(self):
        d = self.a * self.a - 5 * self.b * self.b
        assert d != 0
        return Q5(self.a / d, -self.b / d)
    def __truediv__(self, o):
        o = o if isinstance(o, Q5) else Q5(o); return self * o.inv()
    def __eq__(self, o):
        o = o if isinstance(o, Q5) else Q5(o); return self.a == o.a and self.b == o.b
    def __repr__(self):
        return f"({self.a}+{self.b}*sqrt5)"

# ---- bivariate polynomials in (u,v), dict (i,j)->Q5, truncated ----
DEG = 6
def padd(P, Q):
    R = dict(P)
    for k, v in Q.items(): R[k] = R.get(k, Q5(0)) + v
    return {k: v for k, v in R.items() if v != Q5(0)}
def pmul(P, Q, deg=DEG):
    R = {}
    for (i, j), a in P.items():
        for (k, l), b in Q.items():
            if i + k + j + l <= deg:
                R[(i + k, j + l)] = R.get((i + k, j + l), Q5(0)) + a * b
    return {k: v for k, v in R.items() if v != Q5(0)}
def pscale(P, c): return {k: v * c for k, v in P.items()}
def pinv_series(P, deg=DEG):
    # inverse of polynomial series with nonzero constant term, by Newton iteration
    assert P.get((0, 0), Q5(0)) != Q5(0)
    R = {(0, 0): P[(0, 0)].inv()}
    for _ in range(4):
        # R <- R*(2 - P*R)
        PR = pmul(P, R, deg)
        two_minus = padd({(0, 0): Q5(2)}, pscale(PR, Q5(-1)))
        R = pmul(R, two_minus, deg)
    return R
def homog(P, d): return {k: v for k, v in P.items() if k[0] + k[1] == d}
def pderiv(P, var):
    R = {}
    for (i, j), c in P.items():
        if var == 0 and i > 0: R[(i - 1, j)] = c * i
        if var == 1 and j > 0: R[(i, j - 1)] = c * j
    return R

# ---- system and equilibrium ----
a_par, b_par, m_par, s_par = F(98), F(0), F(126), F(1, 7)
x0 = F(1, 7)
assert x0 * (1 - x0) - m_par * x0 * x0 * x0 / (a_par * x0 * x0 + b_par * x0 + 1) == 0
assert s_par * x0 * (1 - x0 / x0) == 0
# Jacobian at equilibrium: [[1/7,-6/7],[1/7,-1/7]], trace 0, det 5/49
J = [[F(1, 7), F(-6, 7)], [F(1, 7), F(-1, 7)]]
assert J[0][0] + J[1][1] == 0
assert J[0][0] * J[1][1] - J[0][1] * J[1][0] == F(5, 49)
w = Q5(0, F(1, 7))  # sqrt(5)/7
# P = [[fy,0],[-fx,-w]], fy=-6/7, fx=1/7; dx=fy*u, dy=-fx*u-w*v
fy, fx = Q5(F(-6, 7)), Q5(F(1, 7))
dx = {(1, 0): fy}
dy = {(1, 0): -fx, (0, 1): -w}
X = padd({(0, 0): Q5(x0)}, dx)
Y = padd({(0, 0): Q5(x0)}, dy)
# f1 = x(1-x) - m x^2 y/(a x^2+b x+1); f2 = s y (1-y/x), as series in (u,v)
Den = padd(padd(pscale(pmul(X, X), Q5(a_par)), pscale(X, Q5(b_par))), {(0, 0): Q5(1)})
f1 = padd(pmul(X, padd({(0, 0): Q5(1)}, pscale(X, Q5(-1)))),
          pscale(pmul(pmul(pmul(X, X), Y), pinv_series(Den)), Q5(-m_par)))
f2 = pscale(pmul(Y, padd({(0, 0): Q5(1)}, pscale(pmul(Y, pinv_series(X)), Q5(-1)))), Q5(s_par))
# transformed velocity = P^{-1} f; P^{-1} = [[1/fy,0],[-fx/(fy*w),-1/w]] check:
# P=[[fy,0],[-fx,-w]], det=-fy*w, Pinv=1/det*[[-w,0],[fx,fy]]
detP = -fy * w
Pinv = [[-w / detP, Q5(0)], [fx / detP, fy / detP]]
F1 = padd(pscale(f1, Pinv[0][0]), pscale(f2, Pinv[0][1]))
F2 = padd(pscale(f1, Pinv[1][0]), pscale(f2, Pinv[1][1]))
# linear part must be [[0,-w],[w,0]]
assert homog(F1, 1) == {(0, 1): -w}, homog(F1, 1)
assert homog(F2, 1) == {(1, 0): w}, homog(F2, 1)
assert homog(F1, 0) == {} and homog(F2, 0) == {}

# ---- Lyapunov function coefficients (derived by solving the homological
# equations; verified exactly below, so their provenance does not matter) ----
def q(a, b=0): return Q5(F(a), F(b))
V = {
 2: {(2,0): q(F(1,2)), (0,2): q(F(1,2))},
 3: {(3,0): q(F(13,3)), (2,1): q(0,2), (1,2): q(1), (0,3): q(0,F(34,15))},
 4: {(3,1): q(0,F(104,5)), (2,2): q(F(-142,5)), (1,3): q(0,F(34,5)), (0,4): q(F(33,5))},
 5: {(5,0): q(F(-8112,25)), (4,1): q(0,F(-576,5)), (3,2): q(F(-1372,5)),
     (2,3): q(0,F(-11474,25)), (1,4): q(F(132,5)), (0,5): q(0,F(-4662,25))},
 6: {(5,1): q(0,F(-99624,25)), (4,2): q(F(117688,25)), (3,3): q(0,F(-403282,75)),
     (2,4): q(F(-10051,25)), (1,5): q(0,F(-22142,25)), (0,6): q(F(-177841,75))},
}
def Lpoly(P):
    # grad(P) . (-w v, w u)
    return padd(pmul(pderiv(P, 0), {(0, 1): -w}), pmul(pderiv(P, 1), {(1, 0): w}))
focal = {}
for d in range(3, 7):
    total = Lpoly(V[d])
    for k in range(2, d):
        degF = d - k + 1
        if 2 <= degF <= 5:
            total = padd(total, padd(pmul(pderiv(V[k], 0), homog(F1, degF)),
                                     pmul(pderiv(V[k], 1), homog(F2, degF))))
    total = homog(total, d)
    if d % 2 == 1:
        assert total == {}, (d, total)
        focal[d] = Q5(0)
    else:
        # total must be c*(u^2+v^2)^(d/2)
        c = total.get((d, 0), Q5(0))
        expect = {}
        for i in range(d // 2 + 1):
            from math import comb
            expect[(d - 2 * i, 2 * i)] = c * comb(d // 2, i)
        expect = {k: v for k, v in expect.items() if v != Q5(0)}
        assert total == expect, (d, total, expect)
        focal[d] = c
assert focal[4] == Q5(0), focal[4]
assert focal[6] == Q5(F(-1168, 35)), focal[6]
print("weak focus order 2: focal4 =", focal[4], " focal6 =", focal[6])

# ---- unfolding transversality ----
# Along b=0, x0=1/7, m=(6/7)(a/49+1)*49, s=fx(a) (Hopf), the first focal
# value is a positive multiple of -G(a) where
# G(a) = (80/823543)a^3 + (16/2401)a^2 - (544/343)a  (see README).
c3, c2, c1 = F(80, 823543), F(16, 2401), F(-544, 343)
G = lambda A: c3 * A**3 + c2 * A**2 + c1 * A
assert G(F(98)) == 0
assert 3 * c3 * 98**2 + 2 * c2 * 98 + c1 == F(864, 343) != 0
assert G(F(97)) < 0 < G(F(99))
print("G(97) =", G(F(97)), " G(98) = 0  G'(98) =", F(864, 343))
# alpha = (fx(a)-s)/2, so d alpha/ds = -1/2 != 0: (a,s) -> (l1,alpha)
# is a local diffeomorphism at the Bautin point.  Hence parameters with
# alpha<0<l1 arbitrarily close exist (rational ones by density), and the
# Bautin normal form alpha*r + l1*r^3 + l2*r^5 (l2<0) has two small
# positive roots: two limit cycles around (1/7,1/7), inside x>0,y>0,
# the inner unstable and the outer stable.
print(json.dumps({"interval": ["2", "2"]}))
