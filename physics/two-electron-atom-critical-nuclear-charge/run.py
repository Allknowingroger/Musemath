"""Certified enclosure for two-electron-atom-critical-nuclear-charge.

Trial function in Hylleraas coordinates s=r1+r2, t=r1-r2, u=|r1-r2|:
  psi = exp(-alpha*s) * sum_i c_i (alpha*s)^a (alpha*t)^(2b) (alpha*u)^k,
summed over a+2b+k <= 10, alpha = 21/50, at Z = 91109/100000.
The Rayleigh quotient <psi|H_Z|psi>/<psi|psi> is evaluated in exact
rational arithmetic (fractions.Fraction throughout; the embedded
coefficients are the exact binary64 values listed, converted with
Fraction(float), which is exact).  It is below -Z^2/2, so
inf sigma(H_Z) < -Z^2/2 and Z_c <= Z = 0.91109 < 0.9111.
The lower end 1/2 is Lieb's bound N < 2Z+1 (see README).
Prints {"interval": ["1/2", "0.91109"]}.
"""
import json
import math
from fractions import Fraction

ALPHA = Fraction(21, 50)
Z = Fraction(91109, 100000)
D = 10
COEF = [
0.12284016307927965,
0.11628253011675298,
-0.021949582511471784,
0.0037242671035043477,
5.2450170059115804e-05,
-0.00010304697529769412,
-4.756165064036384e-06,
5.247951622808038e-06,
-7.178344219334116e-07,
4.025011319934479e-08,
-8.704834643265387e-10,
0.0554876703309637,
-0.013663020113114044,
0.0007236553192533025,
0.00014698083522531212,
2.549465371947956e-05,
-8.95465731253031e-06,
8.747075088549633e-07,
-6.148173902057117e-08,
2.738505900296618e-09,
0.0023301003751187888,
-8.285596852533156e-06,
1.0910362887522868e-05,
-2.4285863567696158e-05,
3.6069055362968007e-06,
-7.198688867144524e-08,
-5.816879919136992e-09,
3.1543568339703905e-05,
-3.6336376898890437e-06,
3.3655367511993e-06,
-5.209129362661093e-07,
1.7606045244827128e-08,
4.936810508419397e-07,
-1.3745042668833268e-07,
1.988263289161085e-08,
2.4893707213846556e-09,
-0.12459009526889536,
-0.07955521411769738,
0.022486632560489266,
-0.0042455275951975135,
0.00023639640777786978,
7.536824328746171e-05,
-1.6749532069679434e-05,
1.4124046103406913e-06,
-5.5899591373107064e-08,
9.638117089168746e-10,
-0.02693200652784264,
0.012227016190360472,
-0.0010661057251293898,
-0.00014622822746426263,
3.233779960234785e-05,
-2.5913135712291972e-06,
1.3054879401494704e-07,
-4.7905937464351204e-09,
-0.0009876102288958973,
-2.538254186779106e-05,
5.5120849967150246e-05,
-7.2453265110633064e-06,
1.8295070041750366e-07,
1.176307992943177e-08,
-3.3849248001123786e-06,
-4.760796822231184e-06,
8.749080389935249e-07,
-4.6631409873175624e-08,
4.3123536180276776e-08,
-2.456372084462655e-08,
0.07210648272455959,
0.02291193846794648,
-0.008768602270537053,
0.0016402418864772748,
-0.00016664053301773603,
6.062722418183233e-06,
3.048698133515724e-07,
-3.061190108942539e-08,
5.951351388420824e-10,
0.00408336389365049,
-0.0037758049741320808,
0.0004988206520696679,
-2.6105764219971263e-05,
7.041302010383472e-07,
2.9775164792345026e-09,
-1.947651618417434e-10,
0.00021375987719943153,
-3.372763910137746e-05,
1.4783628296288746e-06,
-3.552623595082486e-08,
-3.1457757562953434e-09,
1.695986907649455e-06,
-2.670526204743598e-07,
3.4721523916197735e-08,
6.312137583192439e-09,
-0.027966417815910565,
-0.0027096898180520067,
0.0016967919950425156,
-0.00027886438037070946,
2.4290633485634e-05,
-1.049458876804557e-06,
1.587703909309209e-08,
6.212453185733562e-11,
0.0002888116453964964,
0.0005045256443874433,
-5.694479666152825e-05,
2.660108710773687e-06,
-8.514229435087066e-08,
1.9912878110301604e-09,
-1.8596276561349593e-05,
2.7893224729832646e-06,
9.997155773137828e-09,
-8.466683526905671e-09,
-2.5438310054431037e-08,
-1.0751529149883057e-08,
0.007373992940231041,
-0.00011284556208625321,
-0.00017561955910324093,
2.5039188934312292e-05,
-1.634222275191557e-06,
4.902028913074481e-08,
-4.6534346218960087e-10,
-0.0001713221981552152,
-3.546063969470537e-05,
2.8529883073367927e-06,
-9.250593363975079e-08,
1.506393551222097e-09,
6.832082821214484e-07,
-1.4746201803271552e-07,
6.588040056861532e-09,
1.8847794953583695e-09,
-0.0013192940072112782,
7.27536464302424e-05,
9.143492910348638e-06,
-1.1944775494962136e-06,
5.289810170435674e-08,
-8.048103414589236e-10,
2.3573587629790686e-05,
1.4457396282754273e-06,
-5.499932297204629e-08,
6.071505137348545e-10,
2.1206571654361145e-09,
1.0864859547314958e-09,
0.00015908150503528108,
-9.011019529799225e-06,
-1.5731748070110865e-07,
2.699852984112094e-08,
-6.46948986910278e-10,
-1.6048027551026744e-06,
-3.854866294762995e-08,
2.6599033087141565e-10,
-3.336878168226302e-10,
-1.267563924805047e-05,
5.348229384927431e-07,
-3.888311845537557e-09,
-1.9547038860184463e-10,
5.6030734693125335e-08,
5.886287179488109e-10,
6.372223162934328e-07,
-1.562737774519863e-08,
1.293600371945032e-10,
-8.053940679299886e-10,
-1.8231309258424533e-08,
1.7846229033826472e-10,
2.2521405115193285e-10,
]

# Polynomials in (s, t, u) as dicts {(a, b, c): coefficient}.
def add(P, Q, scale=Fraction(1)):
    R = dict(P)
    for k, v in Q.items():
        R[k] = R.get(k, Fraction(0)) + scale * v
    return {k: v for k, v in R.items() if v}

def mul(P, Q):
    R = {}
    for (a, b, c), v in P.items():
        for (d, e, f), w in Q.items():
            key = (a + d, b + e, c + f)
            R[key] = R.get(key, Fraction(0)) + v * w
    return R

def deriv(P, var):
    R = {}
    for exp, v in P.items():
        if exp[var]:
            e = list(exp); e[var] -= 1
            R[tuple(e)] = R.get(tuple(e), Fraction(0)) + v * exp[var]
    return R

# Exact moments over s>=0, t in [-s, s], u in [|t|, s], weight exp(-lam*s).
# With t = s*x, u = s*y the s-integral is a Gamma value and the (x, y)
# integral is the rational number below (odd b integrates to zero).
_cache = {}
def moment(a, b, c, lam):
    """Integral of exp(-lam s) (s^2-t^2) u s^a t^b u^c ds dt du."""
    key = ("m", a, b, c)
    if key not in _cache:
        if b % 2:
            _cache[key] = Fraction(0)
        else:
            # 2 * int_0^1 (1-x^2) x^b (1-x^(c+2))/(c+2) dx
            ix = Fraction(2, c + 2) * (Fraction(1, b + 1) - Fraction(1, b + 3)
                                       - Fraction(1, b + c + 3) + Fraction(1, b + c + 5))
            n = a + b + c + 5
            _cache[key] = Fraction(math.factorial(n)) / lam ** (n + 1) * ix
    return _cache[key]

def raw_moment(a, b, c, lam):
    """Integral of exp(-lam s) s^a t^b u^c ds dt du."""
    key = ("r", a, b, c)
    if key not in _cache:
        if b % 2:
            _cache[key] = Fraction(0)
        else:
            ix = Fraction(2, c + 1) * (Fraction(1, b + 1) - Fraction(1, b + c + 2))
            n = a + b + c + 2
            _cache[key] = Fraction(math.factorial(n)) / lam ** (n + 1) * ix
    return _cache[key]

def integ_measure(Q, lam):
    return sum(v * moment(a, b, c, lam) for (a, b, c), v in Q.items())

def potential(PQ, lam):
    # Measure (s^2-t^2)u times [-Z(1/r1+1/r2) + 1/u]
    #   = -4 Z s u + (s^2 - t^2),  since 1/r1+1/r2 = 4s/(s^2-t^2).
    tot = Fraction(0)
    for (a, b, c), v in PQ.items():
        tot += v * (-4 * Z * raw_moment(a + 1, b, c + 1, lam)
                    + raw_moment(a + 2, b, c, lam) - raw_moment(a, b + 2, c, lam))
    return tot

def kinetic(P, Q, lam):
    # (1/2) int (|grad1 psi_P||grad1 psi_Q| + |grad2 psi_P||grad2 psi_Q|)
    # in Hylleraas coordinates, measure pi^2 (s^2-t^2) u ds dt du.
    # Writing A = psi_s, B = psi_t, C = psi_u (exponential stripped),
    # the integrand divided by pi^2 is
    #   (s^2-t^2)u (A_P A_Q + B_P B_Q + C_P C_Q)
    #   + (1/2)[ C_P((A_Q+B_Q)(u^2+st)(s-t) - (A_Q-B_Q)(st-u^2)(s+t))
    #            + P <-> Q ],
    # a polynomial times exp(-lam s); see README for the derivation.
    def abc(R):
        return add(deriv(R, 0), R, -ALPHA), deriv(R, 1), deriv(R, 2)
    Ap, Bp, Cp = abc(P)
    Aq, Bq, Cq = abc(Q)
    tot = Fraction(0)
    for X, Y in [(Ap, Aq), (Bp, Bq), (Cp, Cq)]:
        tot += integ_measure(mul(X, Y), lam)
    def cross(C, A, B):
        # (u^2+st)(s-t) = s u^2 - t u^2 + s^2 t - s t^2
        term1 = mul(mul(C, add(A, B)),
                    {(1, 0, 2): Fraction(1), (0, 1, 2): Fraction(-1),
                      (2, 1, 0): Fraction(1), (1, 2, 0): Fraction(-1)})
        # (st-u^2)(s+t) = s^2 t + s t^2 - s u^2 - t u^2
        term2 = mul(mul(C, add(A, B, Fraction(-1))),
                    {(2, 1, 0): Fraction(1), (1, 2, 0): Fraction(1),
                      (1, 0, 2): Fraction(-1), (0, 1, 2): Fraction(-1)})
        return add(term1, term2, Fraction(-1))
    qtot = add(cross(Cp, Aq, Bq), cross(Cq, Ap, Bp))
    tot += Fraction(1, 2) * sum(v * raw_moment(a, b, c, lam)
                                 for (a, b, c), v in qtot.items())
    return tot

def main():
    basis = [(i, j, k) for i in range(D + 1) for j in range(D // 2 + 1)
             for k in range(D + 1) if i + 2 * j + k <= D]
    assert len(basis) == len(COEF)
    polys = [{(i, 2 * j, k): ALPHA ** (i + 2 * j + k)} for i, j, k in basis]
    coef = [Fraction(x) for x in COEF]  # exact binary64 values
    lam = 2 * ALPHA
    num = Fraction(0)
    den = Fraction(0)
    for i, P in enumerate(polys):
        for j in range(i, len(polys)):
            Q = polys[j]
            pq = mul(P, Q)
            s = integ_measure(pq, lam)
            h = potential(pq, lam) + kinetic(P, Q, lam)
            w = coef[i] * coef[j] * (1 if i == j else 2)
            den += w * s
            num += w * h
    assert den > 0
    # Exact check: Rayleigh quotient below the ionisation threshold.
    assert num / den < -Z * Z / 2, "trial energy not below threshold"
    print(json.dumps({"interval": ["1/2", "0.91109"]}))

if __name__ == "__main__":
    main()
