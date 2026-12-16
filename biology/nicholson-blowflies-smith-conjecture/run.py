#!/usr/bin/env python3
"""Exact Hopf branch coefficient for Nicholson blowflies at c=2.

Equation (brief): x' = -x + q x(t-tau) exp(-x(t-tau)), equilibrium
x* = ln q, c = ln q - 1.  At c = 2 (q = e^2, x* = 3) the Hopf point is
omega = sqrt(c^2-1) = sqrt(3), theta = omega*tau0 = 2*pi/3,
tau0 = 2*pi/(3*sqrt(3)).

Shift u = x-3:  u' = -u - 3 + (3+u(t-tau)) exp(-u(t-tau))
     = -u - 2 u_tau + (1/2) u_tau^2 + 0*u_tau^3 + O(u_tau^4).
Lindstedt-Poincare: u = eps cos(s) + eps^2 u2 + ..., s = Omega t,
Omega = omega + eps^2 w2, tau = tau0 + eps^2 tau2,
delta := w2*tau0 + omega*tau2 (phase correction).
All algebra below is exact in Q(sqrt(3), i) with Fraction pairs.
Result: delta = sqrt(3)/72, w2 = -sqrt(3)/16, hence
tau2 = 1/72 + tau0/16 > 0: the Hopf bifurcation is supercritical;
small periodic orbits branch to tau > tau0, none bifurcate into
tau < tau0.  This does NOT prove global attractivity for any tau
and does not exclude large-amplitude orbits in the LTT gap:
explicitly non-progress for Smith's conjecture.
"""
import json
from fractions import Fraction as F

# --- exact arithmetic in Q(sqrt(3)): pair (a, b) = a + b*sqrt(3) ---
def q(a, b=0): return (F(a), F(b))
def qadd(x, y): return (x[0] + y[0], x[1] + y[1])
def qmul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def qscale(r, x): return (r*x[0], r*x[1])
def qdiv(x, y):  # divide by conjugate, norm a^2-3b^2
    n = y[0]*y[0] - 3*y[1]*y[1]
    return qscale(1/n, qmul(x, (y[0], -y[1])))

# --- complex over Q(sqrt(3)): pair (re, im) ---
def cadd(x, y): return (qadd(x[0], y[0]), qadd(x[1], y[1]))
def cmul(x, y):
    return (qadd(qmul(x[0], y[0]), qscale(F(-1), qmul(x[1], y[1]))),
            qadd(qmul(x[0], y[1]), qmul(x[1], y[0])))
def cscale(r, x): return (qscale(r, x[0]), qscale(r, x[1]))

w = q(0, 1)                      # omega = sqrt(3)
assert qmul(w, w) == q(3)

# Taylor coefficients of (3+v) e^{-v}: 3, 1-3, 3/2-1, 1/2-3/6
a = F(3)
assert (1 - a, a/2 - 1, F(1, 2) - a/6) == (F(-2), F(1, 2), F(0))
b, d = F(1, 2), F(0)            # quadratic / cubic coefficients
c = F(2)

# e^{-i theta}, theta = 2*pi/3: cos = -1/2 = -1/c, sin = sqrt(3)/2
e1 = (q(F(-1, 2)), q(0, F(-1, 2)))
assert qadd(qmul(e1[0], e1[0]), qmul(e1[1], e1[1])) == q(1)
# linear mode: i*omega + 1 + c e^{-i theta} = 0
lin = cadd((q(1), w), cscale(c, e1))
assert lin == (q(0), q(0)), lin

# eps^2: mode 0 amplitude A, mode 2 amplitude U (u2 = A + Re[U e^{2is}])
A = b / (2*(1 + c))
assert A == F(1, 12)
e2 = cmul(e1, e1)               # e^{-2i theta}
U = ((q(F(1, 48))), (q(0, F(1, 144))))  # 1/48 + i/(48 sqrt(3))
# verify (2i omega + 1 + c e^{-2i theta}) U = (b/4) e^{-2i theta}
lhs = cmul(cadd((q(1), qscale(F(2), w)), cscale(c, e2)), U)
assert lhs == cscale(b/4, e2), lhs

# eps^3 resonant solvability:
# [w2 - c*delta*e^{-i theta}]/(2i) + e^{-i theta} K = 0,
# K = b(A + U/2) + 3d/8, i.e. w2 + delta + i omega delta
#     + (2 omega - 2i) K / c = 0   (using e^{-i theta}=(-1-i omega)/c)
K = cadd(cscale(b, cadd((q(A), q(0)), cscale(F(1, 2), U))),
         (q(3*d/8), q(0)))
delta = q(0, F(1, 72))          # sqrt(3)/72
w2 = q(0, F(-1, 16))            # -sqrt(3)/16
term = cmul((qscale(F(2), w), q(-2)), K)          # (2 omega - 2i) K
solv = cadd((qadd(w2, delta), qmul(w, delta)), cscale(1/c, term))
assert solv == (q(0), q(0)), solv

# tau2 = (delta - w2 tau0)/omega = delta/omega - (w2/omega) tau0
assert qdiv(delta, w) == q(F(1, 72))
assert qdiv(w2, w) == q(F(-1, 16))
# hence tau2 = 1/72 + tau0/16 exactly, tau0 = 2 pi/(3 sqrt(3))

# --- rational bounds: pi via Machin + alternating arctan series ---
def arctan_bounds(x, terms=14):
    # arctan x = sum (-1)^k x^{2k+1}/(2k+1), alternating, decreasing
    s, prev = F(0), None
    for k in range(terms):
        t = x**(2*k+1) / (2*k+1)
        s = s + t if k % 2 == 0 else s - t
        prev = s
    # next partial sum brackets from the other side
    k = terms
    t = x**(2*k+1) / (2*k+1)
    s2 = s + t if k % 2 == 0 else s - t
    return min(s, s2), max(s, s2)

lo5, hi5 = arctan_bounds(F(1, 5))
lo239, hi239 = arctan_bounds(F(1, 239), terms=4)
pi_lo, pi_hi = 16*lo5 - 4*hi239, 16*hi5 - 4*lo239
assert F(31415, 10000) < pi_lo < pi_hi < F(31416, 10000)

# sqrt(3) bounds by squaring
s_lo, s_hi = F(1732, 1000), F(1733, 1000)
assert s_lo*s_lo < 3 < s_hi*s_hi

tau0_lo = 2*pi_lo/(3*s_hi)
tau0_hi = 2*pi_hi/(3*s_lo)
tau2_lo = F(1, 72) + tau0_lo/16
tau2_hi = F(1, 72) + tau0_hi/16
lo, hi = F(89, 1000), F(9, 100)
assert lo < tau2_lo < tau2_hi < hi, (tau2_lo, tau2_hi)
print(json.dumps({"interval": [str(lo), str(hi)]}))
