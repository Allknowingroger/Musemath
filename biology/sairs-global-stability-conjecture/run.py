#!/usr/bin/env python3
"""Exact certificate for a SAIRS parameter box (see README.md).

Verifies, in exact rational arithmetic:
  * the parameter box, its volume, beta_A >= delta_I, and R0 > 1 on it;
  * the Jacobian / second-additive-compound row-sum identities as exact
    polynomial identities, and mu_inf(J^[2]) <= -6 on the simplex
    (P = I Li-Muldowney Bendixson bound), uniformly on the box;
  * every numerical inequality used in the explicit persistence /
    compact-absorbing-set argument in README.md.
Prints the claimed interval: the exact volume of the parameter box.
Standard library only.
"""
import json
from fractions import Fraction as F

# ---------------------------------------------------------------- box
BOX = {
    "mu":     (F(899, 100), F(901, 100)),
    "nu":     (F(99, 100),  F(101, 100)),
    "gamma":  (F(899, 10),  F(901, 10)),
    "alpha":  (F(99, 100),  F(101, 100)),
    "deltaA": (F(99, 100),  F(101, 100)),
    "deltaI": (F(99, 100),  F(101, 100)),
    "betaA":  (F(1199, 100), F(1201, 100)),
    "betaI":  (F(99, 100),  F(101, 100)),
}
lo = lambda k: BOX[k][0]
hi = lambda k: BOX[k][1]
for k, (a, b) in BOX.items():
    assert 0 < a < b, k                      # positive, non-degenerate
assert lo("betaA") >= hi("deltaI")           # inside beta_A >= delta_I

volume = F(1)
for k in BOX:
    volume *= hi(k) - lo(k)
assert volume == F(1, 3906250000000), volume

dA_lo = lo("alpha") + lo("deltaA") + lo("mu")   # alpha+delta_A+mu
dA_hi = hi("alpha") + hi("deltaA") + hi("mu")
dI_lo = lo("deltaI") + lo("mu")                 # delta_I+mu
dI_hi = hi("deltaI") + hi("mu")

# R0 lower bound on the box (each factor bounded in the monotone direction)
R0_lo = ((lo("betaA") + lo("alpha") * lo("betaI") / (hi("deltaI") + hi("mu")))
         * (lo("gamma") + lo("mu"))
         / (dA_hi * (hi("nu") + hi("gamma") + hi("mu"))))
assert R0_lo > 1, R0_lo

# ------------------------------------------------- polynomial identities
# Variables: S A I mu nu gamma alpha deltaA deltaI betaA betaI
NV = 11
def var(i):
    e = [0] * NV; e[i] = 1
    return {tuple(e): F(1)}
def const(c):
    return {(0,) * NV: F(c)} if c else {}
def add(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, F(0)) + c
        if r[m] == 0:
            del r[m]
    return r
def neg(p):
    return {m: -c for m, c in p.items()}
def sub(p, q):
    return add(p, neg(q))
def mul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            r[m] = r.get(m, F(0)) + c1 * c2
    return {m: c for m, c in r.items() if c != 0}
def diff(p, i):
    r = {}
    for m, c in p.items():
        if m[i]:
            e = list(m); e[i] -= 1
            r[tuple(e)] = r.get(tuple(e), F(0)) + c * m[i]
    return {m: c for m, c in r.items() if c != 0}

S, A, I, mu, nu, gam, alp, dAp, dIp, bA, bI = (var(i) for i in range(NV))
B = add(mul(bA, A), mul(bI, I))                       # beta_A A + beta_I I
dA = add(add(alp, dAp), mu)
dI = add(dIp, mu)
# Reduced system on S+A+I+R=1, R = 1-S-A-I (see README).
f1 = sub(sub(add(mu, gam), mul(add(add(mu, nu), gam), S)),
         add(add(mul(gam, A), mul(gam, I)), mul(B, S)))
f2 = sub(mul(B, S), mul(dA, A))
f3 = sub(mul(alp, A), mul(dI, I))
f = [f1, f2, f3]
J = [[diff(f[i], j) for j in range(3)] for i in range(3)]
# Second additive compound, basis e1^e2, e1^e3, e2^e3.
M = [[add(J[0][0], J[1][1]), J[1][2], neg(J[0][2])],
     [J[2][1], add(J[0][0], J[2][2]), J[0][1]],
     [neg(J[2][0]), J[1][0], add(J[1][1], J[2][2])]]
# Off-diagonal signs on the simplex (all parameters > 0, S,A,I >= 0):
# M12 = beta_I S >= 0, M13 = gamma + beta_I S > 0, M21 = alpha > 0,
# M23 = -(gamma + beta_A S) < 0, M31 = 0, M32 = B >= 0.  Hence the
# L-infinity logarithmic norm row sums are the signed sums below.
assert M[0][1] == mul(bI, S)
assert M[0][2] == add(gam, mul(bI, S))
assert M[1][0] == alp
assert M[1][2] == neg(add(gam, mul(bA, S)))
assert M[2][0] == {}
assert M[2][1] == B
row1 = add(add(M[0][0], M[0][1]), M[0][2])
row2 = sub(add(M[1][0], M[1][1]), M[1][2])
row3 = add(M[2][1], M[2][2])
# Exact row-sum identities (gamma cancels in rows 1 and 2).
assert row1 == add(neg(add(add(mu, nu), dA)),
                   sub(mul(add(bA, mul(const(2), bI)), S), B))
assert row2 == add(neg(add(add(mu, nu), dI)), sub(add(alp, mul(bA, S)), B))
assert row3 == sub(add(mul(bA, S), B), add(dA, dI))

# mu_inf(J^[2]) <= -6 on the simplex, uniformly on the box:
# row1 <= -(mu+nu+dA) + (beta_A+2 beta_I)      (B >= 0, S <= 1)
# row2 <= -(mu+nu+dI) + alpha + beta_A         (B >= 0, S <= 1)
# row3 <= beta_A - dA - dI  (beta_A S + B = beta_A(S+A)+beta_I I
#                            <= beta_A (S+A+I) <= beta_A, as beta_I <= beta_A)
assert hi("betaI") <= lo("betaA")
assert -(lo("mu") + lo("nu") + dA_lo) + (hi("betaA") + 2 * hi("betaI")) <= -6
assert -(lo("mu") + lo("nu") + dI_lo) + hi("alpha") + hi("betaA") <= -6
assert hi("betaA") - dA_lo - dI_lo <= -6

# --------------------------------------- persistence / absorbing set
# (i) S recovery while A+I <= 1/100:  S' >= C - K S with C, K below
#     (B <= beta_A/100 there).  Barrier at S = 24/25, and S reaches
#     24/25 within time 1/20 from any S >= 0:
#     S(1/20) >= (C/K)(1 - exp(-K/20)), K > 100, exp(-5) < 1/100
#     since e > 27/10 and (27/10)^5 > 100.
C = lo("mu") + lo("gamma") - hi("gamma") / 100 - hi("betaA") / 100
K = hi("mu") + hi("nu") + hi("gamma")
assert K > 100 and F(27, 10) ** 5 > 100
assert C - K * F(24, 25) > 0
assert C / K * F(99, 100) > F(24, 25)
# (ii) u = A + I/20 growth while S >= 24/25: u' >= (11/25)(A+I) >= (11/25) u.
assert lo("betaA") * F(24, 25) - dA_hi + lo("alpha") / 20 >= F(11, 25)
assert lo("betaI") * F(24, 25) - dI_hi / 20 >= F(11, 25)
# (iii) u decay always: u' >= -12 u;  exp(-12/20) = exp(-3/5) > 1/2
#       since e < 14/5 and (14/5)^3 < 32.
assert dA_hi <= 12 and dI_hi <= 12
assert F(14, 5) ** 3 < 32
# (iv) S eventually >= 2/5 and stays: S' >= mu - (beta_A+mu+nu) S
#      (gamma R >= 0, B <= beta_A); barrier value positive.
assert lo("mu") - (hi("betaA") + hi("mu") + hi("nu")) * F(2, 5) > 0
# (v) R eventually >= 1/300 once S >= 2/5:
#     R' >= nu*(2/5) - (gamma+mu) R; barrier value positive.
assert lo("nu") * F(2, 5) - (hi("gamma") + hi("mu")) / 300 > 0
# (vi) A eventually >= 1/20000 once u >= 1/4000 and S >= 2/5:
#      A <= 1/20000 forces I >= 20(u-A) >= 1/250, and then
#      A' >= beta_I*(2/5)*(1/250) - dA/20000 > 0.
assert lo("betaI") * F(2, 5) * F(1, 250) - dA_hi / 20000 > 0
# (vii) I eventually >= 1/500000 once A >= 1/20000:
#       I' >= alpha/20000 - dI*I; barrier value positive.
assert lo("alpha") / 20000 - dI_hi / 500000 > 0

print("certified: box volume %s, R0 > %s > 1, beta_A >= delta_I, "
      "mu_inf(J^[2]) <= -6 on simplex, absorbing-set constants verified"
      % (volume, R0_lo))
print(json.dumps({"interval": [str(volume), str(volume)]}))
