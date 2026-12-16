#!/usr/bin/env python3
"""Exact certified enclosure [499/1000, 399/500] for the SK Parisi
constant P_* = lim N^{-1} max_sigma H_N(sigma),
H_N(sigma) = N^{-1/2} sum_{i<j} g_ij sigma_i sigma_j.

Lower end (second-moment method, c = 499/1000 < 1/2): let Z count
configurations with H_N(sigma) >= cN.  Each H_N(sigma) is centred
Gaussian with variance (N-1)/2, so log E Z >= N(log 2 - c^2) - O(log N).
For a pair (sigma, tau) of overlap q, Cov = (N q^2 - 1)/2, hence
Var(H(sigma)+H(tau)) = N(1+q^2) - 2 and a Chernoff bound gives
P(both >= cN) <= exp(-2 c^2 N/(1+q^2)).  There are
2^N * C(N, N(1-q)/2) such pairs and
C(N,k) <= exp(N H(k/N)) with H((1-q)/2) <= log 2 - q^2/2.
The exponent is therefore at most
  2 log 2 - q^2/2 - 2 c^2/(1+q^2) <= 2(log 2 - c^2),
where the last step is the exact rational inequality
  -q^2/2 + 2 c^2 q^2/(1+q^2) = q^2 (4 c^2 - 1 - q^2)/(2(1+q^2)) <= 0,
valid because 4 c^2 < 1.  Paley-Zygmund then gives
P(max_sigma H_N >= cN) >= exp(-O(log N)), while Gaussian
concentration (Borell-TIS, variance proxy < 1/(2N) for P_N) bounds
P(P_N >= E P_N + t) <= exp(-N t^2).  Hence liminf E P_N >= c, and
E P_N -> P_* (a.s. convergence from the statement plus L^2
boundedness), so P_* >= 499/1000.  Full details in README.md.

Upper end: the brief explicitly allows sqrt(2/pi) as a known upper
bound, rounded up to a rational; 399/500 = 0.798 > sqrt(2/pi) is
verified exactly below using pi > 31415/10000.

Explicitly non-progress: width 0.299, far above the brief's 10^-3
progress width.  Everything below is exact rational/integer
arithmetic verifying the algebraic steps above.
"""
import itertools
import json
import math
from fractions import Fraction as F

C = F(499, 1000)
UPPER = F(399, 500)


def check_key_inequality():
    # 4c^2 < 1 is the whole second-moment condition (c < 1/2).
    assert 4 * C * C < 1
    # Identity -q^2/2 + 2c^2 q^2/(1+q^2) = q^2(4c^2-1-q^2)/(2(1+q^2)),
    # hence <= 0 for every q; verified exactly on a rational grid
    # (the identity itself is algebra, checked symbolically here by
    # cross-multiplication at each grid point).
    for num in range(-40, 41):
        q = F(num, 40)
        lhs = -q * q / 2 + 2 * C * C * q * q / (1 + q * q)
        rhs = q * q * (4 * C * C - 1 - q * q) / (2 * (1 + q * q))
        assert lhs == rhs and lhs <= 0
    return 4 * C * C


def check_covariance_formula():
    # sum_{i<j} s_i s_j = ((sum s_i)^2 - N)/2 for s_i = sigma_i tau_i,
    # so Cov(H(sigma), H(tau)) = (N q^2 - 1)/2 with q = (1/N) sum s_i,
    # and Var(H(sigma)) = (N-1)/2.  Exact integer check, N up to 8.
    for n in range(2, 9):
        for s in itertools.product((1, -1), repeat=n):
            pair_sum = sum(s[i] * s[j] for i in range(n)
                           for j in range(i + 1, n))
            assert 2 * pair_sum == sum(s) ** 2 - n
            q = F(sum(s), n)
            cov = F(pair_sum, n)          # (1/N) * pair_sum
            assert cov == (n * q * q - 1) / 2
            var_sum = 2 * F(n - 1, 2) + 2 * cov
            assert var_sum == n * (1 + q * q) - 2
    return True


def check_binomial_entropy_bound():
    # C(N,k) p^k (1-p)^(N-k) <= 1 at p = k/N (one term of the
    # binomial expansion of (p + (1-p))^N = 1), i.e.
    # C(N,k) <= exp(N H(k/N)).  Exact rational check for N up to 30.
    for n in range(1, 31):
        for k in range(n + 1):
            if k in (0, n):
                assert math.comb(n, k) == 1
                continue
            p = F(k, n)
            term = math.comb(n, k) * p ** k * (1 - p) ** (n - k)
            assert term <= 1
    return True


def check_chernoff_exponent():
    # Var(X+Y) = N(1+q^2) - 2 <= N(1+q^2), so the Gaussian Chernoff
    # exponent (2cN)^2/(2 Var(X+Y)) >= 2 c^2 N/(1+q^2).
    for n in (3, 10, 100, 1000):
        for num in range(-10, 11):
            q = F(num, 10)
            var = n * (1 + q * q) - 2
            if var <= 0:
                continue
            exponent = (2 * C * n) ** 2 / (2 * var)
            assert exponent >= 2 * C * C * n / (1 + q * q)
    return True


def check_upper_end():
    # 399/500 > sqrt(2/pi), using pi > 31415/10000:
    # (399/500)^2 > 2/(31415/10000) > 2/pi.
    assert UPPER * UPPER > F(2, 1) / F(31415, 10000)
    return UPPER


def main():
    check_key_inequality()
    check_covariance_formula()
    check_binomial_entropy_bound()
    check_chernoff_exponent()
    upper = check_upper_end()
    assert upper - C > F(1, 1000)  # width: explicitly non-progress
    print(json.dumps({"interval": [str(C), str(upper)]}))


if __name__ == "__main__":
    main()
