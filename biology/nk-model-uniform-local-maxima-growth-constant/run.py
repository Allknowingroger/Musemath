#!/usr/bin/env python3
"""Exact enclosure of the uniform K=1 NK constant lambda_1 (see README.md).

lambda_1 is, per the brief (Durrett-Limic), the largest eigenvalue of
(Tg)(x) = int_0^1 F2(x+y) g(y) dy on L^2[0,1], where F2(s) = s^2/2 for
0<=s<=1 and F2(s) = 1-(2-s)^2/2 for 1<=s<=2.

With the explicit degree-8 polynomial h below (coefficients over 10^10),
this script verifies in exact rational arithmetic:
  * Th as an exact polynomial, checked against direct piecewise
    integration in y at rational points x;
  * the Rayleigh quotient <h,Th>/<h,h> > LO, hence lambda_1 > LO
    (T is self-adjoint, lambda_1 its largest eigenvalue);
  * h > 0 and HI*h - Th > 0 on all of [0,1], by exact Bernstein
    coefficients with adaptive subdivision, hence lambda_1 <= HI
    (Collatz-Wielandt argument in README.md).
Prints the claimed interval [LO, HI] enclosing lambda_1.
Standard library only.
"""
import json
from fractions import Fraction as F
from math import comb

LO = F(571667752, 1000000000)
HI = F(571667755, 1000000000)

# h(x) = sum COEFFS[i] x^i / 10^10, found by a floating-point Galerkin
# computation in scratch work; only the exact checks below are claimed.
COEFFS = [2453521210, 6804547519, 5649005325, -5831205313, 656558429,
          324972863, -34147881, -24258242, 1006091]
H = [F(c, 10**10) for c in COEFFS]

# ------------------------------------------------------- polynomials
# Polynomials are coefficient lists, ascending, over the rationals.
def padd(p, q):
    r = [F(0)] * max(len(p), len(q))
    for i, c in enumerate(p):
        r[i] += c
    for i, c in enumerate(q):
        r[i] += c
    return r

def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r

def pscale(p, c):
    return [c * a for a in p]

def peval(p, x):
    return sum(c * x**i for i, c in enumerate(p))

def pinteg01(p):
    return sum(c / F(i + 1) for i, c in enumerate(p))

def apply_T(h):
    """Exact polynomial Th for polynomial h.

    Th(x) = int_0^{1-x} (x+y)^2/2 h(y) dy
          + int_{1-x}^1 (1-(2-x-y)^2/2) h(y) dy.
    Expand in monomials y^k and use
    int_0^{1-x} y^k dy = (1-x)^{k+1}/(k+1),
    int_{1-x}^1 y^k dy = (1-(1-x)^{k+1})/(k+1).
    """
    one_minus = [F(1), F(-1)]  # 1-x
    total = [F(0)]
    for k, ck in enumerate(h):
        if ck == 0:
            continue
        for xpow, m, coef in [(2, k, F(1, 2)), (1, k + 1, F(1)),
                              (0, k + 2, F(1, 2))]:
            term = [F(0)] * xpow + [F(1)]
            pw = [F(1)]
            for _ in range(m + 1):
                pw = pmul(pw, one_minus)
            total = padd(total, pscale(pmul(term, pw),
                                       ck * coef / F(m + 1)))
        for xpoly, m, coef in [([F(1)], k, F(1)),
                               (pmul([F(2), F(-1)], [F(2), F(-1)]),
                                k, F(-1, 2)),
                               ([F(2), F(-1)], k + 1, F(1)),
                               ([F(1)], k + 2, F(-1, 2))]:
            pw = [F(1)]
            for _ in range(m + 1):
                pw = pmul(pw, one_minus)
            iprime = padd([F(1)], pscale(pw, F(-1)))
            total = padd(total, pscale(pmul(xpoly, iprime),
                                       ck * coef / F(m + 1)))
    while len(total) > 1 and total[-1] == 0:
        total.pop()
    return total

TH = apply_T(H)

# Independent check of TH: direct exact integration in y at rational x.
def integ_y(a, b, poly):
    return sum(c * (b**(i + 1) - a**(i + 1)) / F(i + 1)
               for i, c in enumerate(poly))

for xs in ["0", "1/7", "1/4", "1/3", "1/2", "2/3", "3/4", "6/7", "1"]:
    x = F(xs)
    p1 = pmul([x * x / 2, x, F(1, 2)], H)                    # (x+y)^2/2 h(y)
    p2 = pmul([F(1) - (2 - x)**2 / 2, (2 - x), F(-1, 2)], H)  # (1-(2-x-y)^2/2) h(y)
    direct = integ_y(F(0), 1 - x, p1) + integ_y(1 - x, F(1), p2)
    assert peval(TH, x) == direct, xs

# ------------------------------------------------- Rayleigh lower bound
rayleigh = pinteg01(pmul(H, TH)) / pinteg01(pmul(H, H))
assert rayleigh > LO, rayleigh

# ------------------------------------------- Bernstein positivity on [0,1]
def bernstein_coeffs(p, a, b):
    """Bernstein coefficients of p on [a,b] (degree = deg p), exact."""
    n = len(p) - 1
    q = [F(0)] * (n + 1)  # power basis in t=(x-a)/(b-a)
    for i, c in enumerate(p):
        for j in range(i + 1):
            q[j] += c * comb(i, j) * a**(i - j) * (b - a)**j
    return [sum(F(comb(k, j), comb(n, j)) * q[j] for j in range(k + 1))
            for k in range(n + 1)]

def assert_positive(p, max_depth=40):
    """p > 0 on [0,1]: Bernstein basis polys are >= 0 on each
    subinterval, so all-positive exact Bernstein coefficients there
    imply p > 0 there. Subdivide adaptively where inconclusive."""
    stack = [(F(0), F(1), 0)]
    nodes = 0
    deepest = 0
    while stack:
        a, b, depth = stack.pop()
        nodes += 1
        deepest = max(deepest, depth)
        if all(c > 0 for c in bernstein_coeffs(p, a, b)):
            continue
        assert depth < max_depth, "positivity not certified"
        m = (a + b) / 2
        stack.append((a, m, depth + 1))
        stack.append((m, b, depth + 1))
    return nodes, deepest

h_nodes, h_depth = assert_positive(H)
diff = padd(pscale(H, HI), pscale(TH, F(-1)))  # HI*h - Th
d_nodes, d_depth = assert_positive(diff)

print("certified: Rayleigh quotient %s > %s; h > 0 on [0,1] "
      "(Bernstein, %d nodes, depth %d); HI*h-Th > 0 on [0,1] "
      "(Bernstein, %d nodes, depth %d); lambda_1 in [%s, %s]"
      % (rayleigh, LO, h_nodes, h_depth, d_nodes, d_depth, LO, HI))
print(json.dumps({"interval": [str(LO), str(HI)]}))
