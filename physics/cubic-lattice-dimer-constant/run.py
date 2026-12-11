"""Certified lower enclosure for the cubic-lattice dimer constant.

Method (see README.md for the derivation and references): Lavi's
reflection inequality gives, with q = p/6 the edge-occupancy density,
a >= a*(q), the positive root of a(1-2q+a) = q^2, and Csikvari's
entropy-gap identity then gives a gain over the Schrijver bound
B0 = (1/2) log(3125/1296) of at least

    J = integral_0^{1/6} -3 log(1 - 4 a*(q)^2 / (q(1-q))) dq.

The integrand is increasing on (0, 1/6] (proved in README.md), so a
left-endpoint Riemann sum is a rigorous lower bound for J.  Each term
is evaluated with mpmath interval arithmetic at the exact rational
left endpoint; only lower interval endpoints are summed.  The upper
endpoint 0.4576 is the one-sided allowance stated in the problem
brief (Lundow 2001).
"""
import json

from mpmath import iv

iv.dps = 25
N = 200000


def integrand_lower(i):
    """Lower interval endpoint of the integrand at q = i/(6N)."""
    if i == 0:
        return iv.mpf(0)
    q = iv.mpf(i) / (6 * N)
    # a*(q) = q^2 / ((sqrt((1-2q)^2 + 4q^2) + (1-2q)) / 2), the
    # cancellation-free form of the positive root of a(1-2q+a)=q^2.
    a = q * q / ((iv.sqrt((1 - 2 * q) ** 2 + 4 * q * q) + (1 - 2 * q)) / 2)
    x = 4 * a * a / (q * (1 - q))
    return -3 * iv.log(1 - x)


total = iv.mpf(0)
for i in range(N):
    total += integrand_lower(i)
gain = total / (6 * N)
b0 = iv.log(iv.mpf(3125) / 1296) / 2
lower = b0 + gain

# Floor the certified lower endpoint to 8 decimal places, exactly:
# iv.floor of an interval is an interval; its lower end is an integer
# not exceeding 10^8 * (true lower bound).
scaled = lower * 10**8
# int() truncates the stored (rounded-down) lower endpoint toward
# zero; the value is positive, so this is a floor of a lower bound.
lo_units = int(scaled.a)
lo = f"{lo_units // 10**8}.{lo_units % 10**8:08d}"
print(json.dumps({"interval": [lo, "0.4576"]}))
