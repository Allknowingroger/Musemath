"""Exact rational dual certificate: lambda_c(Z^2) >= 9/25 for the contact process.

Window W (sites below), inner sites I = sites whose four neighbours lie in W.
Certificate: a finite sum F(xi_W) of two kinds of terms, each with exact
rational multiplier num/10000000:

  type 0 (stationarity): multiplier * (L f_A)(xi), where A is a nonempty
    subset of I, f_A(xi) = prod_{i in A} xi_i, and L is the contact-process
    generator at lambda = 9/25 (recovery rate 1, infection rate
    lambda * (# infected neighbours)).  Only flips at sites of A change f_A,
    and their rates depend only on W since A subset I, so (L f_A)(xi) is a
    well-defined function of xi_W, computed below directly from the flip
    definition.  For any invariant measure mu, E_mu[L f_A] = 0.
  type 1 (translation): multiplier * (prod_{i in A} xi_i - prod_{i in A0} xi_i),
    where A0 is a translate of A (asserted below).  For any
    translation-invariant mu the two expectations are equal, so this term
    also has expectation 0.

Hence E_mu[F] = 0 for every translation-invariant invariant measure mu.
This program verifies in exact rational arithmetic, by enumerating all
2^|W| window configurations, that F(xi_W) >= xi_center for every
configuration.  Therefore the infection density rho = E_mu[xi_center]
satisfies rho <= E_mu[F] = 0, so rho = 0: there is no nontrivial
translation-invariant invariant measure at lambda = 9/25.  In particular
lambda_c(Z^2) >= 9/25 (above lambda_c the upper invariant measure is
translation invariant with rho > 0).

The multipliers were found by floating-point LP (cutting-plane dual of the
finite-window LP relaxation: positivity, normalisation, translation
invariance of moments up to order 4, stationarity for monomials on I;
objective density; L1-regularised feasibility with a positive margin),
then rounded to denominator 10000000.  Floating point is search only: the
inequality above is re-verified here exactly, so rounding cannot create
a false certificate.  Minimum exact slack over all configurations is
asserted >= 0 (it is 0 at the all-healthy configuration, where F = 0).

Claim semantics: the printed interval [9/25, 971/500] encloses lambda_c:
the lower endpoint is the certified bound proved here; the upper endpoint
971/500 = 1.942 is CITED from the brief (rigorous upper bound for the 1D
contact process) via restriction to a line -- in the graphical coupling,
infections from off the line only add, so the Z^2 process dominates the
1D process on a line and lambda_c(Z^2) <= lambda_c(Z) <= 1.942.  The
upper endpoint is not computed here.
"""
from fractions import Fraction
import json

LAM = Fraction("9/25")
D = 10000000
W = [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0)]
INNER = [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
CENTER = (0, 0)
# (type, A site indices, A0 site indices, multiplier numerator over D)
ENTRIES = [(0, (2,), (), -284662017), (0, (5,), (), -415423914), (0, (6,), (), -1406653506), (0, (7,), (), -285750742), (0, (10,), (), -416513555), (0, (2, 5), (), 198478625), (0, (2, 6), (), 616203460), (0, (2, 7), (), 198478625), (0, (2, 10), (), 246497498), (0, (5, 6), (), 252975967), (0, (5, 7), (), 246537481), (0, (5, 10), (), 174529589), (0, (6, 7), (), 613179224), (0, (6, 10), (), 249949186), (0, (7, 10), (), 174529589), (0, (2, 5, 6), (), -174251811), (0, (2, 5, 7), (), -46619653), (0, (2, 5, 10), (), -46589878), (0, (2, 6, 7), (), -174251811), (0, (2, 6, 10), (), -181992929), (0, (2, 7, 10), (), -46589878), (0, (5, 6, 7), (), -182023298), (0, (5, 6, 10), (), -174251811), (0, (5, 7, 10), (), -46619653), (0, (6, 7, 10), (), -174251811), (0, (2, 5, 6, 7), (), 37529764), (0, (2, 5, 6, 10), (), 37505850), (0, (2, 5, 7, 10), (), 7925091), (0, (2, 6, 7, 10), (), 37505850), (0, (5, 6, 7, 10), (), 37529764), (0, (2, 5, 6, 7, 10), (), -6694486), (1, (1,), (0,), 252130935), (1, (3,), (0,), 205448593), (1, (4,), (0,), 149652609), (1, (6,), (0,), -1515338245), (1, (8,), (0,), 102970267), (1, (9,), (0,), 299597489), (1, (11,), (0,), 252915147), (1, (12,), (0,), 150044880), (1, (1, 6), (0, 3), -216925498), (1, (2, 7), (0, 3), 81971940), (1, (3, 8), (0, 3), -100000), (1, (4, 9), (0, 3), -100000), (1, (5, 10), (0, 3), 293367426), (1, (6, 11), (0, 3), -158013869), (1, (9, 12), (0, 3), -100000), (1, (2, 8), (1, 7), -4412306), (1, (1, 5), (0, 2), -221104914), (1, (2, 6), (0, 2), 1026434871), (1, (3, 7), (0, 2), -174422572), (1, (5, 9), (0, 2), -212483261), (1, (7, 11), (0, 2), -165800919), (1, (10, 12), (0, 2), -150044880), (1, (1, 4), (0, 1), -100000), (1, (2, 5), (0, 1), 211645113), (1, (3, 6), (0, 1), -319347615), (1, (6, 9), (0, 1), -55591751), (1, (7, 10), (0, 1), 163694254), (1, (8, 11), (0, 1), -100000), (1, (11, 12), (0, 1), -100000), (1, (7, 9), (2, 4), 50000), (1, (1, 9), (0, 6), -50000), (1, (2, 10), (0, 6), 312114953), (1, (3, 11), (0, 6), -50000), (1, (6, 12), (0, 6), -90081707), (1, (2, 3), (1, 2), -174030631), (1, (4, 5), (1, 2), -149652609), (1, (6, 7), (1, 2), 1026435201), (1, (7, 8), (1, 2), -102970267), (1, (9, 10), (1, 2), -212875532), (1, (10, 11), (1, 2), -212875532), (1, (4, 6), (1, 3), -91171348), (1, (5, 7), (1, 3), 312215869), (1, (6, 8), (1, 3), -220844521), (1, (9, 11), (1, 3), -100000), (1, (2, 3, 7), (1, 2, 6), 140773457), (1, (4, 5, 9), (1, 2, 6), 100000), (1, (5, 6, 10), (1, 2, 6), -460321072), (1, (6, 7, 11), (1, 2, 6), 130762814), (1, (9, 10, 12), (1, 2, 6), 100000), (1, (5, 7, 10), (1, 3, 6), 10698586), (1, (9, 11, 12), (1, 3, 6), 100000), (1, (1, 5, 6), (0, 2, 3), 57822904), (1, (2, 6, 7), (0, 2, 3), -183784208), (1, (3, 7, 8), (0, 2, 3), 100000), (1, (5, 9, 10), (0, 2, 3), 125761304), (1, (1, 4, 6), (0, 1, 3), -2126933), (1, (2, 5, 7), (0, 1, 3), 6236280), (1, (3, 6, 8), (0, 1, 3), -4209347), (1, (5, 7, 11), (1, 3, 7), 3172360), (1, (2, 7, 8), (1, 6, 7), 4412306), (1, (2, 3, 6), (1, 2, 5), 161333746), (1, (5, 6, 9), (1, 2, 5), 28340696), (1, (6, 7, 10), (1, 2, 5), -330647899), (1, (7, 8, 11), (1, 2, 5), 100000), (1, (10, 11, 12), (1, 2, 5), 100000), (1, (1, 4, 5), (0, 1, 2), 100000), (1, (2, 5, 6), (0, 1, 2), -313457381), (1, (3, 6, 7), (0, 1, 2), 160245022), (1, (6, 9, 10), (0, 1, 2), 27251055), (1, (7, 10, 11), (0, 1, 2), 125761304), (1, (3, 5, 7), (2, 4, 6), 3222360), (1, (7, 9, 11), (2, 4, 6), 50000), (1, (6, 7, 9), (1, 2, 4), 3172360), (1, (6, 8, 9), (1, 3, 4), -50000), (1, (3, 5, 6), (2, 4, 5), -50000), (1, (8, 9, 11), (3, 4, 6), 50000), (1, (2, 3, 11), (1, 2, 10), -3170250), (1, (5, 7, 12), (1, 3, 10), 3172360), (1, (1, 4, 9), (0, 1, 6), 50000), (1, (2, 5, 10), (0, 1, 6), 8571653), (1, (3, 5, 11), (2, 4, 10), -3220250), (1, (1, 5, 9), (0, 2, 6), 50000), (1, (2, 6, 10), (0, 2, 6), -312114953), (1, (3, 7, 11), (0, 2, 6), 50000), (1, (6, 10, 12), (0, 2, 6), 90081707), (1, (2, 7, 10), (0, 3, 6), 8571653), (1, (3, 8, 11), (0, 3, 6), 50000), (1, (2, 8, 10), (1, 7, 9), 3220250), (1, (2, 3, 10), (1, 2, 9), 3170250), (1, (4, 5, 6), (1, 2, 3), 91171348), (1, (5, 6, 7), (1, 2, 3), -312215869), (1, (6, 7, 8), (1, 2, 3), 220844521), (1, (9, 10, 11), (1, 2, 3), 100000), (1, (5, 6, 7, 10), (1, 2, 3, 6), -10698586), (1, (9, 10, 11, 12), (1, 2, 3, 6), -100000), (1, (6, 7, 10, 11), (1, 2, 5, 6), 27251055), (1, (1, 4, 5, 6), (0, 1, 2, 3), 2126933), (1, (2, 5, 6, 7), (0, 1, 2, 3), -6236280), (1, (3, 6, 7, 8), (0, 1, 2, 3), 4209347), (1, (6, 7, 9, 10), (1, 2, 4, 5), -3172360), (1, (7, 9, 10, 11), (2, 4, 5, 6), -3272360), (1, (2, 5, 6, 11), (0, 1, 2, 7), 3172360), (1, (2, 5, 9, 11), (0, 1, 5, 7), -3172360), (1, (2, 3, 6, 11), (1, 2, 5, 10), -2231153), (1, (5, 7, 10, 12), (1, 3, 6, 10), -3172360), (1, (1, 4, 5, 9), (0, 1, 2, 6), -50000), (1, (2, 5, 6, 10), (0, 1, 2, 6), -8571653), (1, (3, 5, 6, 11), (2, 4, 5, 10), 3220250), (1, (2, 6, 7, 10), (0, 2, 3, 6), -8571653), (1, (3, 7, 8, 11), (0, 2, 3, 6), -50000), (1, (2, 7, 8, 10), (1, 6, 7, 9), -3220250), (1, (2, 3, 7, 10), (1, 2, 6, 9), 2231153)]

idx = {p: i for i, p in enumerate(W)}
assert CENTER in idx
for p in INNER:
    assert all((p[0]+dx, p[1]+dy) in idx for dx, dy in [(1,0),(-1,0),(0,1),(0,-1)])

def shape(A):
    pts = [W[i] for i in A]
    return min(tuple(sorted((q[0]-p[0], q[1]-p[1]) for q in pts)) for p in pts)

for typ, A, A0, num in ENTRIES:
    assert num != 0
    if typ == 0:
        assert A and all(W[i] in INNER for i in A)
    else:
        assert len(A) == len(A0) and shape(A) == shape(A0)

ci = idx[CENTER]
min_slack = None
for s in range(1 << len(W)):
    bits = [(s >> i) & 1 for i in range(len(W))]
    total = Fraction(0)
    for typ, A, A0, num in ENTRIES:
        if typ == 0:
            f = 1
            for i in A:
                f *= bits[i]
            val = Fraction(0)
            for i in A:
                p = W[i]
                neigh = sum(bits[idx[(p[0]+dx, p[1]+dy)]]
                            for dx, dy in [(1,0),(-1,0),(0,1),(0,-1)])
                rate = Fraction(1) if bits[i] else LAM * neigh
                flipped = 1
                for j in A:
                    flipped *= (1 - bits[j]) if j == i else bits[j]
                val += rate * (flipped - f)
            total += Fraction(num, D) * val
        else:
            ma = 1
            for i in A:
                ma *= bits[i]
            m0 = 1
            for i in A0:
                m0 *= bits[i]
            total += Fraction(num, D) * (ma - m0)
    slack = total - bits[ci]
    if min_slack is None or slack < min_slack:
        min_slack = slack
assert min_slack >= 0, min_slack
print("certified lambda_c >= " + str(LAM) + "; exact min slack " + str(min_slack))
print(json.dumps({"interval": [str(LAM), "971/500"]}))
