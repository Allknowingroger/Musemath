#!/usr/bin/env python3
"""Certified enclosure of the Chvatal-Sankoff constant gamma_4.

Lower bound: gamma_4 = sup_n E[L_n]/n (superadditivity, stated in the
brief), so gamma_4 >= E[L_11]/11.  E[L_11] is computed EXACTLY here.

Exact expectation computation.  Fix X (length n=11).  As Y is built one
letter at a time, the relevant state is the LCS profile
    S = { s_1 < s_2 < ... < s_L },  s_k = least i with LCS(X[:i], Y) = k,
so L = |S| = LCS(X, Y).  Appending a letter c to Y updates the profile by
    s'_k = min(s_k, next position of c in X strictly after s_{k-1})
(with s_0 = 0), and s'_{L+1} = next position of c after s_L if it exists:
a common subsequence of length k in X[:i], Y+c either does not use the new
letter (giving s_k) or ends with it at the first c after a prefix of X
already achieving k-1.  This transition rule is asserted below against
direct LCS dynamic programming for every X in {0,1,2,3}^4, every
Y in {0,1,2,3}^3 and every appended letter.

Counting Y strings by profile is a deterministic-transition DP over the
2^11 subsets S.  X ranges over representatives of the orbits of
{0,1,2,3}^11 under alphabet permutation (canonical first-occurrence
form), each weighted by its orbit size 4!/(4-u)! where u = number of
distinct letters used; LCS is invariant under relabelling the alphabet,
so this counts every pair (X, Y) exactly once.  The DP is vectorised
with NumPy in chunks of representatives.  All counts are integers
(per-representative Y-counts <= 4^11, weighted chunk sums < 2^53), so
float64 arithmetic on them is exact integer arithmetic; the final total
is rounded to the exact integer it must equal and cross-checked by the
total pair count.  As a further check the same machinery at n=4 is
asserted against brute-force enumeration of all 4^8 pairs.

Upper bound: gamma_4 <= 773/1000 by the first-moment method.  For any k,
P(L_n >= k) <= C(n,k)^2 4^{-k} (expected number of pairs of index sets
of size k carrying equal strings), and C(n,k) <= 2^{n H2(k/n)}.  With
a = 773/1000 and k = ceil(a n), the exponent per letter tends to
2 H2(a) - 2a < 0 because H2(a) < a, which is the exact integer
inequality asserted below:
    H2(773/1000) < 773/1000
    iff 1000^1000 < 2^773 * 773^773 * 227^227.
Hence P(L_n >= ceil(a n)) decays exponentially, E[L_n] <= ceil(a n) +
n P(L_n > ceil(a n)), and gamma_4 = lim E[L_n]/n <= a.  See README.md
for the full derivation.

Both ends are explicitly NON-PROGRESS: the brief records claimed bounds
0.625620068 <= gamma_4 <= 0.678862, far inside this enclosure.  The
interval printed is [E[L_11]/11, 773/1000], an exact enclosure of
gamma_4, not an improvement on either end.
"""

import itertools
import json
import math
from fractions import Fraction

import numpy as np

N = 11


def lcs_len(x, y):
    dp = [0] * (len(y) + 1)
    for a in x:
        prev = 0
        for j, b in enumerate(y, 1):
            t = dp[j]
            dp[j] = prev + 1 if a == b else max(dp[j], dp[j - 1])
            prev = t
    return dp[-1]


def profile(x, y):
    """Subset S (bit i-1 set iff s_k = i for some k) for strings x, y."""
    S, prev = 0, 0
    for i in range(1, len(x) + 1):
        cur = lcs_len(x[:i], y)
        if cur > prev:
            S |= 1 << (i - 1)
        prev = cur
    return S


def transition_table(n):
    """T[mask, S] = profile after appending a letter whose occurrence
    positions in X are given by mask (bit i-1 = position i)."""
    size = 1 << n
    s_of = [[i + 1 for i in range(n) if S >> i & 1] for S in range(size)]
    pos_of = [[p + 1 for p in range(n) if M >> p & 1] for M in range(size)]
    T = np.zeros((size, size), dtype=np.int64)
    for M in range(size):
        pos = pos_of[M]
        for S in range(size):
            s, out, prev = s_of[S], [], 0
            for k in range(len(s) + 1):
                nxt = next((p for p in pos if p > prev), None)
                if k < len(s):
                    out.append(s[k] if nxt is None else min(s[k], nxt))
                    prev = s[k]
                elif nxt is not None:
                    out.append(nxt)
            T[M, S] = sum(1 << (v - 1) for v in out)
    return T


def check_transition_rule():
    T = transition_table(4)
    for x in itertools.product(range(4), repeat=4):
        masks = [sum(1 << i for i, a in enumerate(x) if a == c)
                 for c in range(4)]
        for y in itertools.product(range(4), repeat=3):
            S = profile(x, y)
            for c in range(4):
                assert T[masks[c], S] == profile(x, y + (c,)), (x, y, c)


def representatives(n):
    """Canonical strings under alphabet permutation, with orbit sizes."""
    out = []

    def rec(prefix, used):
        if len(prefix) == n:
            out.append((tuple(prefix),
                        math.factorial(4) // math.factorial(4 - used)))
            return
        for c in range(min(used + 1, 4)):
            prefix.append(c)
            rec(prefix, max(used, c + 1))
            prefix.pop()

    rec([], 0)
    return out


def total_lcs_sum(n, chunk=2000):
    """Exact sum of LCS(X, Y) over all 4^n x 4^n pairs (X, Y)."""
    reps = representatives(n)
    states = 1 << n
    T = transition_table(n)
    pop = np.array([bin(s).count("1") for s in range(states)],
                   dtype=np.float64)
    total = 0  # exact integer accumulation over chunks
    pairs = 0
    for a in range(0, len(reps), chunk):
        batch = reps[a:a + chunk]
        m = len(batch)
        masks = np.zeros((m, 4), dtype=np.int64)
        weights = np.array([w for _, w in batch], dtype=np.float64)
        for r, (x, _w) in enumerate(batch):
            for i, c in enumerate(x):
                masks[r, c] |= 1 << i
        dp = np.zeros((m, states))
        dp[:, 0] = 1.0
        repidx = np.repeat(np.arange(m), states)
        for _step in range(n):
            ndp = np.zeros_like(dp)
            for c in range(4):
                idx = repidx * states + T[masks[:, c]].ravel()
                ndp += np.bincount(idx, weights=dp.ravel(),
                                    minlength=m * states).reshape(m, states)
            dp = ndp
        # Every count here is an integer and every partial sum is < 2^53,
        # so float64 represents them exactly.
        chunk_total = (weights[:, None] * dp * pop[None, :]).sum()
        chunk_pairs = (weights[:, None] * dp).sum()
        assert chunk_total == int(chunk_total)
        assert chunk_pairs == int(chunk_pairs)
        total += int(chunk_total)
        pairs += int(chunk_pairs)
    assert pairs == 4 ** (2 * n), (pairs, n)
    return total


def main():
    check_transition_rule()

    # Machinery cross-check at n=4 against brute force over all pairs.
    brute4 = sum(lcs_len(x, y)
                 for x in itertools.product(range(4), repeat=4)
                 for y in itertools.product(range(4), repeat=4))
    assert total_lcs_sum(4) == brute4

    total = total_lcs_sum(N)
    expected = Fraction(total, 4 ** (2 * N))          # E[L_11], exact
    lower = expected / N                              # <= gamma_4

    # Upper bound 773/1000: exact integer form of H2(773/1000) < 773/1000.
    assert 1000 ** 1000 < 2 ** 773 * 773 ** 773 * 227 ** 227
    upper = Fraction(773, 1000)

    assert lower < upper
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()
