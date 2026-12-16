#!/usr/bin/env python3
"""Exactly three positive steady states for one Feliu-Helmer network.

Network (30) with n=2, a=(0,3), b=(1,2):
    3 X2  <->  X1 + 2 X2        (rates l1 = l2 = 1/256)
    X_i   <->  0                (c_i = 1; kappa = (50, 1))
i.e. the single reversible non-flow reaction is
    l1 * x2^3  forward,  l2 * x1 * x2^2  backward.

With s = l1*x2^3 - l2*x1*x2^2 and d = b - a = (1,-1), the steady-state
equations (b_i-a_i)*s - c_i*x_i + kappa_i = 0 are
    s - x1 + 50 = 0,     -s - x2 + 1 = 0,
so x1 = 50 + s, x2 = 1 - s, and positivity is exactly -50 < s < 1.
Substituting gives the univariate equation F(s) = 0 with
    F(s) = (1/256)*(1-s)^3 - (1/256)*(50+s)*(1-s)^2 - s
         = (1/256)*(1-s)^2*(-49-2s) - s,
a cubic with leading coefficient -1/128 (verified exactly below).
Exact sign evaluations
    F(-20) > 0,  F(-10) < 0,  F(-2) > 0,  F(0) < 0
give a root in each of (-20,-10), (-10,-2), (-2,0) by continuity;
a cubic has at most three real roots, so these are all of them.
Each root s gives a distinct positive steady state
(x1,x2) = (50+s, 1-s) with x1 in (30,40), (40,48), (48,50) and
x2 in (11,21), (3,11), (1,3) respectively.  Hence this network has
exactly three positive steady states: the conjectured maximum three
is attained.  This is explicitly NON-PROGRESS: disproving
Conjecture 4.1 requires an instance with at least four, and no such
instance is claimed.  [3,3] is the exact count for this instance,
not a bound on the maximum over all networks.
"""
import json
from fractions import Fraction as Fr

a = (0, 3)
b = (1, 2)
l1 = l2 = Fr(1, 256)
c = (Fr(1), Fr(1))
kappa = (Fr(50), Fr(1))

assert all(a[i] != b[i] for i in range(2))
assert l1 > 0 and l2 > 0 and all(v > 0 for v in c + kappa)
d = tuple(b[i] - a[i] for i in range(2))
assert d == (1, -1)
# x_i = (kappa_i + d_i s)/c_i: x1 = 50+s, x2 = 1-s; positivity -50<s<1.

def F(s):
    x1, x2 = 50 + s, 1 - s
    return l1 * x2**3 - l2 * x1 * x2**2 - s

# F is a cubic: exact values at 5 points determine it; check the
# claimed closed form and leading coefficient by finite differences.
def G(s):
    return Fr(1, 256) * (1 - s) ** 2 * (-49 - 2 * s) - s

for s in [Fr(-37), Fr(-3, 2), Fr(0), Fr(5, 7), Fr(11)]:
    assert F(s) == G(s)
# third finite difference of a cubic p is 6 * (leading coefficient)
h = Fr(1)
third = F(Fr(3)) - 3 * F(Fr(2)) + 3 * F(Fr(1)) - F(Fr(0))
assert third == 6 * Fr(-1, 128), third
# fourth finite difference vanishes: degree at most 3
fourth = F(Fr(4)) - 4 * F(Fr(3)) + 6 * F(Fr(2)) - 4 * F(Fr(1)) + F(Fr(0))
assert fourth == 0

pts = [Fr(-20), Fr(-10), Fr(-2), Fr(0)]
vals = [F(s) for s in pts]
assert vals == [Fr(1151, 256), Fr(-949, 256), Fr(107, 256), Fr(-49, 256)], vals
assert vals[0] > 0 > vals[1] and vals[1] < 0 < vals[2] and vals[2] > 0 > vals[3]
# Root brackets lie inside the positivity interval (-50, 1), and the
# corresponding (x1, x2) boxes are positive and pairwise disjoint.
brackets = [(pts[i], pts[i + 1]) for i in range(3)]
for lo, hi in brackets:
    assert -50 < lo < hi < 1
    assert 50 + lo > 0 and 1 - hi > 0  # x1 > 0, x2 > 0 throughout

print("a=(0,3) b=(1,2) l1=l2=1/256 c=(1,1) kappa=(50,1)")
print("F(-20)=1151/256>0 F(-10)=-949/256<0 F(-2)=107/256>0 F(0)=-49/256<0")
print("cubic F: exactly 3 roots, in (-20,-10), (-10,-2), (-2,0);")
print("exactly 3 positive steady states (x1,x2)=(50+s,1-s).")
print("Non-progress: attains conjectured max 3; disproof needs >=4.")
print(json.dumps({"interval": ["3", "3"]}))
