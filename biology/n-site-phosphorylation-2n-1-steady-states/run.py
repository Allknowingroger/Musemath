#!/usr/bin/env python3
"""Exact count of positive steady states, n=5 phosphorylation network.

Instance defined by positive-coefficient polynomials A (deg 4), B (deg 5,
B(0)=0), C (deg 5) below and totals E_tot = F_tot = 1, S_tot = 60000.
See README.md for the derivation: positive steady states are in bijection
with roots t > 0 of the degree-12 polynomial P constructed here satisfying
s = (t-1)/(B(t)-t*A(t)) > 0, and such a steady state is nondegenerate
(Jacobian restricted to the compatibility class nonsingular) iff the root
is simple.  This program verifies, in exact rational arithmetic only:
  * the rate constants derived from A, B, C are positive rationals and
    realise the stated alpha/beta/gamma relations;
  * P is squarefree (gcd(P, P') is constant), so every root is simple;
  * by Sturm sequences, exactly 5 roots t > 0 satisfy s > 0.
Hence the instance has exactly 5 nondegenerate positive steady states.
"""
from fractions import Fraction as F
import json

# A_i (i=0..4), B_i (i=0..5), C_i (i=0..5), exact decimals.
A = [F(x) for x in ("0.5706", "0.9547", "0.8278", "0.5363", "1.284")]
B = [F(x) for x in ("0", "0.01028", "0.7284", "2.498", "0.1429", "1.308")]
C = [F(x) for x in ("0.04983", "0.8483", "0.4079", "37.56", "10.38", "8.307")]
S_TOT = F(60000)
N = 5

# ---- polynomial arithmetic over Q, coefficients low-to-high ----
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0))
                 for i in range(n)])

def sub(p, q):
    return add(p, [-x for x in q])

def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)

def scale(p, c):
    return trim([c * x for x in p])

def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))]) if len(p) > 1 else [F(0)]

def divmodp(p, q):
    p = trim(p[:]); q = trim(q)
    assert q != [F(0)]
    quo = [F(0)] * max(1, len(p) - len(q) + 1)
    while len(p) >= len(q) and p != [F(0)]:
        k = len(p) - len(q)
        c = p[-1] / q[-1]
        quo[k] = c
        p = sub(p, mul(q, [F(0)] * k + [c]))
    return trim(quo), trim(p)

def gcdp(p, q):
    while q != [F(0)]:
        _, r = divmodp(p, q)
        p, q = q, r
    return p

def ev(p, x):
    r = F(0)
    for c in reversed(p):
        r = r * x + c
    return r

# ---- rate constants from A, B, C (see README) ----
G = C[:]                                   # G_i = C_i, i=0..5
alpha = [A[i] / G[i] for i in range(N)]    # ES_i = alpha_i S_i E
beta = [B[i + 1] / G[i + 1] for i in range(N)]  # FS_{i+1} = beta_i S_{i+1} F
gamma = [G[i + 1] / G[i] for i in range(N)]     # S_{i+1} = gamma_i t S_i
rates = []
for i in range(N):
    c_i = F(1); b_i = F(1); a_i = 2 * alpha[i]          # alpha = a/(b+c)
    f_i = alpha[i] / (gamma[i] * beta[i])               # gamma = c*alpha/(f*beta)
    e_i = F(1); d_i = beta[i] * (e_i + f_i)             # beta = d/(e+f)
    assert a_i / (b_i + c_i) == alpha[i]
    assert d_i / (e_i + f_i) == beta[i]
    assert c_i * alpha[i] / (f_i * beta[i]) == gamma[i]
    assert all(x > 0 for x in (a_i, b_i, c_i, d_i, e_i, f_i))
    rates.append((a_i, b_i, c_i, d_i, e_i, f_i))
assert all(x > 0 for x in A) and all(x > 0 for x in B[1:]) and B[0] == 0
assert all(x > 0 for x in C)

# ---- univariate polynomial P(t) = t (B-A) (B-tA) (H(t) - S_TOT) ----
D = sub(B, [F(0)] + A)                     # B(t) - t A(t)
BmA = sub(B, A + [F(0)])                   # B(t) - A(t)
AtB = add([F(0)] + A, B)                   # t A(t) + B(t)
inner = add(mul(C, [F(0)] + BmA), mul(AtB, D))
P = sub(mul([F(-1), F(1)], inner),
        scale(mul([F(0), F(1)], mul(BmA, D)), S_TOT))
assert len(P) - 1 == 12, len(P) - 1
assert ev(P, F(1)) != 0

# squarefree => every root simple => nondegenerate (README)
g = gcdp(P, deriv(P))
assert len(g) == 1, "P not squarefree"

# ---- Sturm sequence and root isolation on (0, bound] ----
seq = [P, deriv(P)]
while True:
    _, r = divmodp(seq[-2], seq[-1])
    if r == [F(0)]:
        break
    seq.append(scale(r, F(-1)))

def variations(x):
    signs = []
    for p in seq:
        v = ev(p, x)
        if v != 0:
            signs.append(1 if v > 0 else -1)
    return sum(1 for u, v in zip(signs, signs[1:]) if u != v)

def count_roots(lo, hi):
    return variations(lo) - variations(hi)

bound = F(1) + max(abs(c / P[-1]) for c in P[:-1])
total = count_roots(F(0), bound)
print("positive roots of P:", total)

# isolate each positive root; determine sign of (t-1) and D(t) on its interval
intervals = []
stack = [(F(0), bound, total)]
while stack:
    lo, hi, k = stack.pop()
    if k == 0:
        continue
    if k == 1:
        # refine until signs of t-1 and D(t) are constant on [lo, hi]
        while True:
            dlo, dhi = ev(D, lo), ev(D, hi)
            if lo > 1 or hi < 1:
                if dlo != 0 and dhi != 0 and (dlo > 0) == (dhi > 0):
                    break
            mid = (lo + hi) / 2
            assert ev(P, mid) != 0
            if count_roots(lo, mid) == 1:
                hi = mid
            else:
                lo = mid
        intervals.append((lo, hi))
    else:
        mid = (lo + hi) / 2
        assert ev(P, mid) != 0
        k1 = count_roots(lo, mid)
        stack.append((lo, mid, k1))
        stack.append((mid, hi, k - k1))

assert len(intervals) == total
good = 0
for lo, hi in sorted(intervals):
    t_sign = 1 if lo > 1 else -1            # sign of t-1
    d_sign = 1 if ev(D, lo) > 0 else -1     # sign of D(t) = B - tA
    s_positive = (t_sign * d_sign) > 0      # s = (t-1)/D > 0
    print("root in (%s, %s): s>0 is %s" % (float(lo), float(hi), s_positive))
    if s_positive:
        good += 1

print("nondegenerate positive steady states:", good)
assert good == 5
print(json.dumps({"interval": ["5", "5"]}))
