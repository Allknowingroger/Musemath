#!/usr/bin/env python3
"""Exact block lower bound for the Nussinov constant beta.

beta = lim_n E[N(X_n)]/n = sup_n E[N(X_n)]/n (superadditivity, per brief),
where N(x) is the maximum number of noncrossing base pairs (i,j) with
j-i-1 >= 3 and {x_i,x_j} in {{A,U},{G,C},{G,U}}, X_n uniform.

Hence beta >= E[N(X_L)]/L for every L, and beta <= 1/2 since the pairs
of any structure are disjoint.  This program computes sum_x N(x) over
ALL 4^15 strings of length L=15 exactly, giving

    beta >= 4130605732 / (15 * 4^15) = 1032651433/4026531840
         = 0.2564617576...

This does NOT meet the brief's target (L > 0.30 or U < 0.49): it is a
bounded, explicitly non-progress enclosure [1032651433/4026531840, 1/2],
above the brief's length-11 enumeration value 0.21985... only because
the block is longer.  No progress over existing open work is claimed.

Exact enumeration method (bitset DP over all strings at once):
Fix the first F=4 letters; the remaining V=11 letters range over all
4^11 strings, indexed by their base-4 digits.  For each interval
[i,j] and threshold t we compute a bitset B[i][j][t] over these
4^11 strings: bit x is set iff N(x restricted to [i,j]) >= t.
Recurrence, by whether position i is paired in an optimal structure:
  N(i..j) >= t  iff  N(i+1..j) >= t, or for some k >= i+4 with
  x_i compatible with x_k, N(i+1..k-1) + N(k+1..j) >= t-1
  (pair i with k; the two subintervals are independent parts of any
  noncrossing structure, and conversely combine with (i,k)).
The sum condition is the OR over a of
  (N(i+1..k-1) >= a) AND (N(k+1..j) >= t-1-a),
with threshold 0 being the all-ones bitset.  Compatibility bitsets
for each pair of positions are built exactly from the digit patterns.
Then sum_x N(x) over a chunk is sum_t popcount(B[0][L-1][t]).

Chunks are paired by the letter permutation A<->C, G<->U, which maps
compatible pairs AU->CG, GC->UA, GU->UG, hence preserves N; it has
no fixed letter, so no chunk is mapped to itself and each computed
chunk total is doubled.

Sanity check: the same code with L=11, F=0 reproduces the brief's
exact enumeration sum 10143452 (E[N(X_11)]/11 = 10143452/(11*4^11)).

Stdlib only, exact integer arithmetic throughout.
"""
import json
import sys

# Letters 0=A, 1=C, 2=G, 3=U.  COMP[a] = letters compatible with a:
# A-U, C-G, G-C/U, U-A/G.
COMP = {0: (3,), 1: (2,), 2: (1, 3), 3: (0, 2)}
V = 11                      # varying positions per chunk
TOTAL = 1 << (2 * V)        # 4^11 strings per chunk
ALL = (1 << TOTAL) - 1


def build_patterns():
    """Digit-pattern bitsets over the 4^V varying strings.

    single[s][a]: bitset where varying position s holds a letter
    compatible with letter a.  pair[(s,t)]: positions s,t compatible.
    The base-4 digit of position s in the string index cycles with
    period 4^(s+1), each digit value occupying a block of 4^s indices.
    """
    single = []
    eq_all = []
    for s in range(V):
        block = 1 << (2 * s)
        period = block * 4
        eq = []
        for a in range(4):
            pat = ((1 << block) - 1) << (a * block)
            shift = period
            while shift < TOTAL:
                pat |= pat << shift
                shift *= 2
            eq.append(pat & ALL)
        eq_all.append(eq)
        single.append([_or(eq[d] for d in COMP[a]) for a in range(4)])
    pair = {}
    for s in range(V):
        for t in range(s + 1, V):
            pat = 0
            for a in range(4):
                pat |= eq_all[s][a] & single[t][a]
            pair[(s, t)] = pat
    return single, pair


def _or(it):
    pat = 0
    for x in it:
        pat |= x
    return pat


def chunk_sum(L, F, fixed, single, pair):
    """sum of N(x) over all completions of the fixed prefix."""
    compat = [[0] * L for _ in range(L)]
    for i in range(L):
        for k in range(i + 4, L):
            if i < F and k < F:
                compat[i][k] = ALL if fixed[k] in COMP[fixed[i]] else 0
            elif i < F:
                compat[i][k] = single[k - F][fixed[i]]
            elif k < F:
                compat[i][k] = single[i - F][fixed[k]]
            else:
                compat[i][k] = pair[(i - F, k - F)]

    # B[i][j][t] for t = 0..tmax; a structure with m pairs needs at
    # least 2m+3 positions (innermost hairpin loop >= 3), so
    # tmax = (len-3)//2.
    B = [[None] * L for _ in range(L)]
    for i in range(L):
        B[i][i] = [ALL]
    for ln in range(2, L + 1):
        tm = max(0, (ln - 3) // 2) if ln >= 5 else 0
        for i in range(L - ln + 1):
            j = i + ln - 1
            lst = [ALL] + [0] * tm
            unpaired = B[i + 1][j]
            for t in range(1, tm + 1):
                res = unpaired[t] if t < len(unpaired) else 0
                s = t - 1
                for k in range(i + 4, j + 1):
                    c = compat[i][k]
                    if not c:
                        continue
                    if s == 0:
                        res |= c
                        continue
                    left = B[i + 1][k - 1] if k - 1 >= i + 1 else [ALL]
                    right = B[k + 1][j] if k + 1 <= j else [ALL]
                    cand = 0
                    alo = max(0, s - (len(right) - 1))
                    ahi = min(s, len(left) - 1)
                    for a in range(alo, ahi + 1):
                        if a == 0:
                            cand |= right[s]
                        elif a == s:
                            cand |= left[s]
                        else:
                            cand |= left[a] & right[s - a]
                        if cand == ALL:
                            break
                    res |= c & cand
                    if res == ALL:
                        break
                lst[t] = res
            B[i][j] = lst
    return sum(x.bit_count() for x in B[0][L - 1][1:])


def total_sum(L, F, single, pair):
    """sum_x N(x) over all 4^L strings, chunked by the first F letters."""
    if F == 0:
        return chunk_sum(L, 0, [], single, pair)
    perm = [1, 0, 3, 2]  # A<->C, G<->U preserves compatibility and N
    tot = 0
    for code in range(4 ** F):
        fixed = [(code >> (2 * i)) & 3 for i in range(F)]
        tcode = sum(perm[fixed[i]] << (2 * i) for i in range(F))
        if code > tcode:
            continue  # paired chunk, counted by doubling below
        assert code != tcode  # perm has no fixed letter
        tot += 2 * chunk_sum(L, F, fixed, single, pair)
    return tot


def main():
    single, pair = build_patterns()

    # Sanity: reproduce the brief's exact length-11 enumeration.
    tot11 = total_sum(11, 0, single, pair)
    assert tot11 == 10143452, tot11

    tot15 = total_sum(15, 4, single, pair)
    assert tot15 == 4130605732, tot15

    # beta >= E[N(X_15)]/15 = tot15/(15*4^15); beta <= 1/2 (disjoint pairs).
    from fractions import Fraction
    lo = Fraction(tot15, 15 * 4 ** 15)
    assert lo == Fraction(1032651433, 4026531840)
    assert lo < Fraction(30, 100)  # target L > 0.30 NOT met: non-progress
    print(f"sum11={tot11} sum15={tot15} lo={lo}={float(lo):.10f} "
          f"brief11={10143452/(11*4**11):.10f}", file=sys.stderr)
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}",
                                     "1/2"]}))


if __name__ == "__main__":
    main()
