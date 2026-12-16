#!/usr/bin/env python3
"""Exact Hopf branch coefficient for x' = -x + 2/(1 + x(t-tau)^20).

At tau0 = arccos(-1/10)/sqrt(99) the characteristic equation
lambda + 1 + 10 exp(-lambda tau) = 0 has roots lambda = +- i sqrt(99).
Writing the bifurcating periodic solution (scaled time s, u = x - 1) as
u = eps cos(s) + eps^2 u2(s) + ..., Omega = sqrt(99) + eps^2 w2 + ...,
tau = tau0 + eps^2 tau2 + ..., the eps^3 solvability (mode e^{is})
condition determines w2 and delta = sqrt(99) tau2 + tau0 w2 exactly.
This program verifies every algebraic step in exact arithmetic over
Q(sqrt(99), i) (pairs of Fractions) and bounds tau2 in [112/25, 9/2]
using exact rational bounds for arccos(-1/10) and sqrt(99).
tau2 > 0: the Hopf bifurcation is supercritical, so the small periodic
branch lies at tau > tau0, not below it.  This is NOT progress on the
global-attractivity gap [tau1, tau0): it excludes only a subcritical
branch near tau0.  The interval printed is for tau2, not for the
largest certified global-attractivity threshold.
"""
import json
from fractions import Fraction as F
from math import factorial

# Elements of Q(sqrt(99)): (a, b) = a + b*sqrt(99), a, b Fractions.
def q(a, b=0):
    return (F(a), F(b))

def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])

def qmul(x, y):
    return (x[0] * y[0] + 99 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def qinv(x):
    d = x[0] * x[0] - 99 * x[1] * x[1]
    assert d != 0
    return (x[0] / d, -x[1] / d)

def qscale(c, x):
    return (c * x[0], c * x[1])

# Complex numbers over Q(sqrt(99)): (re, im).
def c(re_, im_=None):
    return (re_, im_ if im_ is not None else q(0))

def cadd(x, y):
    return (qadd(x[0], y[0]), qadd(x[1], y[1]))

def cmul(x, y):
    return (qadd(qmul(x[0], y[0]), qscale(F(-1), qmul(x[1], y[1]))),
            qadd(qmul(x[0], y[1]), qmul(x[1], y[0])))

def cscale(k, x):
    return (qscale(F(k), x[0]), qscale(F(k), x[1]))

def cdiv(x, y):
    # x / y = x * conj(y) / |y|^2, |y|^2 in Q(sqrt(99))
    norm = qadd(qmul(y[0], y[0]), qmul(y[1], y[1]))
    num = cmul(x, (y[0], qscale(F(-1), y[1])))
    inv = qinv(norm)
    return (qmul(num[0], inv), qmul(num[1], inv))

ZERO = c(q(0))
ONE = c(q(1))
I = c(q(0), q(1))
W = q(0, 1)                      # sqrt(99)
# Delay factor for mode e^{is}: E = exp(-i phi0), phi0 = arccos(-1/10),
# cos(phi0) = -1/10, sin(phi0) = sqrt(99)/10.
E = c(q(F(-1, 10)), q(0, F(-1, 10)))
Ec = c(q(F(-1, 10)), q(0, F(1, 10)))   # conjugate, mode e^{-is} factor

# |E| = 1 and characteristic equation at lambda = i sqrt(99):
assert cmul(E, Ec) == ONE
char = cadd(cadd(ONE, c(q(0), W)), cscale(10, E))
assert char == ZERO, char

# Taylor coefficients of f(1+u) - 1 = -10u + 5u^2 + 330u^3 + O(u^4),
# f(x) = 2/(1+x^20): verify (1+(1+u)^20)(1-10u+5u^2+330u^3) = 2 + O(u^4)
# with exact integer polynomial arithmetic.
from math import comb
poly = [0] * 24
base = [comb(20, k) for k in range(21)]
base[0] += 1                     # 1 + (1+u)^20
tay = [1, -10, 5, 330]
for i, a in enumerate(base):
    for j, b in enumerate(tay):
        poly[i + j] += a * b
assert poly[:4] == [2, 0, 0, 0], poly[:4]

# Order eps^2: w u2' + u2 + 10 u2(s-phi0) = 5 u1(s-phi0)^2, u1 = cos(s).
# Mode m multiplier L_m = i m w + 1 + 10 E^m.
def L(m):
    Em = ONE
    for _ in range(abs(m)):
        Em = cmul(Em, E if m >= 0 else Ec)
    return cadd(cadd(ONE, c(q(0), qscale(F(m), W))), cscale(10, Em))

def Emode(m):
    Em = ONE
    for _ in range(abs(m)):
        Em = cmul(Em, E if m >= 0 else Ec)
    return Em

half = F(1, 2)
u1d = {1: cscale(half, E), -1: cscale(half, Ec)}   # delayed u1 coeffs
rhs2 = {0: cscale(5 * 2, cmul(u1d[1], u1d[-1])),
        2: cscale(5, cmul(u1d[1], u1d[1])),
        -2: cscale(5, cmul(u1d[-1], u1d[-1]))}
u2 = {}
for m in (0, 2, -2):
    u2[m] = cdiv(rhs2[m], L(m))
    assert cmul(L(m), u2[m]) == rhs2[m]
assert u2[0] == c(q(F(5, 22)))

# Order eps^3, mode e^{is} solvability.  Nonlinear mode-1 coefficient:
# 10 * (u1d * u2d)_1 + 330 * (u1d^3)_1, where u2d_m = u2[m] E^m.
prod = cadd(cmul(u1d[1], u2[0]),
            cmul(u1d[-1], cmul(u2[2], Emode(2))))
cube = cscale(3, cmul(cmul(u1d[1], u1d[1]), u1d[-1]))
nonlin = cadd(cscale(10, prod), cscale(330, cube))

# Solvability: -i w2/2 + 5 i E delta + nonlin = 0 with w2, delta real.
# 5 i E = sqrt(99)/2 - i/2, so the real part is (sqrt(99)/2) delta +
# Re(nonlin) and the imaginary part is -w2/2 - delta/2 + Im(nonlin);
# each determines one unknown uniquely.  Candidate exact values:
delta = q(0, F(8287, 33396))            # 8287 sqrt(99)/33396
w2 = q(0, F(-421775, 16698))            # -421775 sqrt(99)/16698
eq = cadd(cadd(c(q(0), qscale(F(-1, 2), w2)),
               cmul(c(q(0), q(5)), cmul(E, c(delta)))),
          nonlin)
assert eq == ZERO, eq

# tau2 = (delta - tau0 w2)/sqrt(99)
#      = 8287/33396 + (421775/16698) tau0,  tau0 = arccos(-1/10)/sqrt(99).
# Exact rational bounds: cos is decreasing on [0, pi]; bound cos at
# rational points by alternating Taylor series (terms decrease in
# magnitude from k=1 on for x <= 1.672, so consecutive partial sums
# bracket cos(x)).
def cos_bounds(x):
    terms = [F((-1) ** k) * x ** (2 * k) / factorial(2 * k)
             for k in range(14)]
    s10 = sum(terms[:11])
    s11 = sum(terms[:12])
    return min(s10, s11), max(s10, s11)

lo1, hi1 = cos_bounds(F(167, 100))       # cos(1.67) > -1/10
lo2, hi2 = cos_bounds(F(209, 125))       # cos(1.672) < -1/10
assert lo1 > F(-1, 10), lo1
assert hi2 < F(-1, 10), hi2
phi_lo, phi_hi = F(167, 100), F(209, 125)
# sqrt(99) bounds by squaring:
w_lo, w_hi = F(9949, 1000), F(199, 20)
assert w_lo * w_lo < 99 < w_hi * w_hi
tau0_lo, tau0_hi = phi_lo / w_hi, phi_hi / w_lo
tau2_lo = F(8287, 33396) + F(421775, 16698) * tau0_lo
tau2_hi = F(8287, 33396) + F(421775, 16698) * tau0_hi
assert F(112, 25) < tau2_lo < tau2_hi < F(9, 2), (tau2_lo, tau2_hi)

print("Hopf branch coefficient tau2 in [112/25, 9/2] (exact bounds "
      f"{tau2_lo} .. {tau2_hi}); tau2 > 0, supercritical")
print(json.dumps({"interval": ["112/25", "9/2"]}))
