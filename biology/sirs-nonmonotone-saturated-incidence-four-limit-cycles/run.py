"""Exact weak-focus (Bautin) certificate for the SIRS model.

NON-PROGRESS: certifies 2 small-amplitude limit cycles bifurcating from an
endemic equilibrium.  The record in the brief is 3 (weak focus of order 3)
and the target is 4; [2, 2] is the certified attainable count here, NOT a
maximum.  All arithmetic is exact in Q(sqrt(1161)).
"""
import json
from fractions import Fraction as F

# ---- exact arithmetic in Q(sqrt(1161)): element a + b*sqrt(1161) ----
class Q:
    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)
    def __add__(self, o): o = o if isinstance(o, Q) else Q(o); return Q(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __neg__(self): return Q(-self.a, -self.b)
    def __sub__(self, o): return self + (-(o if isinstance(o, Q) else Q(o)))
    def __rsub__(self, o): return Q(o) - self
    def __mul__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.a * o.a + 1161 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def inv(self):
        d = self.a * self.a - 1161 * self.b * self.b
        assert d != 0
        return Q(self.a / d, -self.b / d)
    def __truediv__(self, o): return self * (o if isinstance(o, Q) else Q(o)).inv()
    def __eq__(self, o): o = o if isinstance(o, Q) else Q(o); return self.a == o.a and self.b == o.b
    def sign(self):
        # exact sign of a + b*sqrt(1161)
        if self.b == 0: return (self.a > 0) - (self.a < 0)
        if self.a == 0: return (self.b > 0) - (self.b < 0)
        if (self.a > 0) == (self.b > 0): return 1 if self.a > 0 else -1
        cmp = self.a * self.a - 1161 * self.b * self.b
        assert cmp != 0
        # |a| vs |b|sqrt(1161)
        if self.a > 0: return 1 if cmp > 0 else -1
        return -1 if cmp > 0 else 1
    def __repr__(self): return f"({self.a} + {self.b}*sqrt(1161))"

# ---- parameters ----
# b=3, d=1, delta=1, mu=2 (gamma=d+mu=3), endemic eq S=I=R=1 (N=b/d=3).
alpha = Q(F(61, 256), F(1, 256))          # (61+sqrt(1161))/256
beta = Q(F(-5, 8)) - Q(F(11, 8)) * alpha
k = Q(F(9, 8)) * (Q(1) - alpha)
assert Q(128) * alpha * alpha - Q(61) * alpha + Q(5) == Q(0)
assert alpha.sign() > 0 and (Q(1) - alpha).sign() > 0
# beta > -2 sqrt(alpha)  <=>  beta^2 < 4 alpha (beta<0), exact:
assert beta.sign() < 0 and (Q(4) * alpha - beta * beta).sign() > 0
D0 = Q(1) + beta + alpha                    # denominator at I=1
assert D0 == Q(F(3, 8)) * (Q(1) - alpha) and D0.sign() > 0
assert k.sign() > 0
# equilibrium: incidence k*1*1/D0 = 3 = gamma; R eq mu*1=(d+delta)*1
assert k / D0 == Q(3)
print("alpha =", alpha, " beta =", beta, " k =", k)
print("beta^2 < 4*alpha exact; D(I)=1+beta I+alpha I^2 > 0 for all I")

# ---- planar reduction and polynomial time rescaling ----
# N=S+I+R=3, R=3-S-I.  f = 6-2S-I - kIS/D(I), g = kIS/D(I) - 3I.
# Multiply by D(I)>0 (orientation-preserving time rescale), shift S=1+x, I=1+y.
# Polynomials: dict (i,j) -> Q coefficient of x^i y^j.
def padd(*ps):
    r = {}
    for p in ps:
        for m, c in p.items(): r[m] = r.get(m, Q(0)) + c
    return {m: c for m, c in r.items() if c != Q(0)}
def pmul(p, q):
    r = {}
    for (i, j), c in p.items():
        for (u, v), d in q.items(): r[(i + u, j + v)] = r.get((i + u, j + v), Q(0)) + c * d
    return {m: c for m, c in r.items() if c != Q(0)}
def pscale(p, s): return {m: c * s for m, c in p.items() if c * s != Q(0)}
def pderiv(p, var):
    r = {}
    for (i, j), c in p.items():
        if var == 0 and i: r[(i - 1, j)] = c * i
        if var == 1 and j: r[(i, j - 1)] = c * j
    return r
def homog(p, d): return {m: c for m, c in p.items() if sum(m) == d}

Dp = {(0, 0): D0, (0, 1): beta + Q(2) * alpha, (0, 2): alpha}
linS = {(0, 0): Q(3), (1, 0): Q(-2), (0, 1): Q(-1)}   # 6-2(1+x)-(1+y)
inc = {(0, 0): k, (1, 0): k, (0, 1): k, (1, 1): k}   # k(1+x)(1+y)
Fp = padd(pmul(linS, Dp), pscale(inc, Q(-1)))
Gp = padd(inc, pscale(pmul({(0, 0): Q(3), (0, 1): Q(3)}, Dp), Q(-1)))
assert homog(Fp, 0) == {} and homog(Gp, 0) == {}      # equilibrium at origin
Fh = {d: homog(Fp, d) for d in range(1, 4)}
Gh = {d: homog(Gp, d) for d in range(1, 4)}
# Jacobian (rescaled): D0 * [[-5,-9],[3,5]], trace 0, det 2*D0^2 > 0
assert Fh[1] == {(1, 0): Q(-5) * D0, (0, 1): Q(-9) * D0}
assert Gh[1] == {(1, 0): Q(3) * D0, (0, 1): Q(5) * D0}
print("Jacobian trace 0, det 2*D0^2 > 0: Hopf point")

# ---- Lyapunov focal values, exact linear algebra over Q(sqrt(1161)) ----
def solve_linear(M, rhs):
    n = len(rhs); A = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != Q(0))
        A[col], A[piv] = A[piv], A[col]
        A[col] = [v / A[col][col] for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != Q(0):
                A[r] = [v - A[r][col] * w for v, w in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]

V2 = {(2, 0): Q(1), (1, 1): Q(F(10, 3)), (0, 2): Q(3)}  # (3x^2+10xy+9y^2)/3
assert padd(pmul(pderiv(V2, 0), Fh[1]), pmul(pderiv(V2, 1), Gh[1])) == {}
# V2 positive definite: disc (10/3)^2 - 12 < 0
assert Q(F(100, 9)) - Q(12) == Q(F(-8, 9))
Vs = {2: V2}; focal = {}
for deg in range(3, 7):
    known = {}
    for j in range(2, deg):
        m = deg - j + 1
        if 2 <= m <= 3:
            known = padd(known, pmul(pderiv(Vs[j], 0), Fh[m]), pmul(pderiv(Vs[j], 1), Gh[m]))
    # unknowns: V_deg coefficients (+ residual coeff if deg even); one
    # coefficient is free (kernel = multiples of V2^(deg/2) / rotation),
    # fix the x^deg coefficient to 0 and solve the square subsystem.
    cols = []
    for jj in range(deg + 1):
        V = {(deg - jj, jj): Q(1)}
        e = padd(pmul(pderiv(V, 0), Fh[1]), pmul(pderiv(V, 1), Gh[1]))
        cols.append([e.get((deg - t, t), Q(0)) for t in range(deg + 1)])
    if deg % 2 == 0:
        P = {(0, 0): Q(1)}
        for _ in range(deg // 2): P = pmul(P, V2)
        cols.append([-P.get((deg - t, t), Q(0)) for t in range(deg + 1)])
    rhs = [-known.get((deg - t, t), Q(0)) for t in range(deg + 1)]
    # drop first unknown (fixed 0) and last equation if overdetermined by one
    if deg % 2 == 0:
        M = [[cols[c][r] for c in range(1, len(cols))] for r in range(deg + 1)]
        sol = [Q(0)] + solve_linear(M, rhs)
    else:
        M = [[cols[c][r] for c in range(len(cols))] for r in range(deg + 1)]
        sol = solve_linear(M, rhs)
    Vs[deg] = {(deg - jj, jj): sol[jj] for jj in range(deg + 1) if sol[jj] != Q(0)}
    if deg % 2 == 0: focal[deg] = sol[-1]
    # verify the full identity Vdot_deg = focal * V2^(deg/2) (or 0)
    lhs = padd(pmul(pderiv(Vs[deg], 0), Fh[1]), pmul(pderiv(Vs[deg], 1), Gh[1]), known)
    if deg % 2 == 0:
        P = {(0, 0): Q(1)}
        for _ in range(deg // 2): P = pmul(P, V2)
        assert lhs == pscale(P, focal[deg]), (deg, lhs, focal[deg])
    else:
        assert lhs == {}, (deg, lhs)
assert focal[4] == Q(0)
assert focal[6].sign() > 0
print("weak focus order exactly 2: focal4 = 0, focal6 =", focal[6], "> 0")

# ---- unfolding transversality ----
# Family 1 (trace kept 0, eq kept): alpha varies, beta=-5/8-11alpha/8,
# k=9(1-alpha)/8.  Its first focal residual is the rational function
#   r(alpha) = -3(128 alpha^2 - 61 alpha + 5) / (4(alpha-1))
# (same Lyapunov normalization; verified at the point above: r(alpha)=0).
# r'(alpha) = -3(256 alpha - 61)/(4(alpha-1)) at the root, and
# 256 alpha - 61 = sqrt(1161) > 0, alpha - 1 < 0, so r'(alpha) > 0.
assert Q(256) * alpha - Q(61) == Q(0, 1)
print("d(first focal)/d(alpha) > 0 along trace-zero family")
# Family 2: beta -> beta+s, k -> 3(D0+s) keeps eq (1,1); trace of the
# unrescaled Jacobian = -8 + u(s), u(s)=3(1-alpha)/(D0+s), u(0)=8,
# d(trace)/ds = -8/D0 != 0.  Hence (alpha,s) -> (focal1, trace) has
# triangular Jacobian with nonzero diagonal: full rank.  Bautin normal
# form then gives parameters arbitrarily close with 2 small limit cycles
# around (S,I)=(1,1) (inner/outer of opposite stability), R=3-S-I>0 nearby.
assert Q(3) * (Q(1) - alpha) / D0 == Q(8)
print("d(trace)/d(beta-shift) = -8/D0 != 0; Bautin unfolding full rank")
print(json.dumps({"interval": ["2", "2"]}))
