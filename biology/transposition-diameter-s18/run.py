"""Certified enclosure [10, 11] for TD(18), transposition diameter of S_18.

Explicitly NON-PROGRESS: the brief already records 10 <= TD(18) <= 11
and TD(18) in {10, 11} is open. This program independently certifies
the lower bound 10 from scratch (exact integer arithmetic, exhaustive
enumeration of the relevant moves) and cites the upper bound 11 from
the brief, labelled as cited. It does not determine TD(18).

Lower bound (computed here). Let rev = [18, 17, ..., 1]. For a
permutation p of [n], c_odd(p) is the number of odd cycles of the
Bafna-Pevzner cycle graph, computed here as the odd cycles of the map
x -> ext[pos(x)+1] - 1 on {0, ..., n}, where ext = [0, p_1..p_n, n+1]
and pos(x) is the position of x in ext. The identity has c_odd = n+1.
Standard theory, also stated in the problem brief's verification
contract: one block transposition changes c_odd by -2, 0 or +2.
Here n = 18 and c_odd(rev) = 1, so sorting rev in 9 moves would need
c_odd to rise 1 -> 19, i.e. every one of the 9 moves must be a
"+2 move". This program enumerates all C(19,3) = 969 transpositions
of rev: exactly 95 reach c_odd = 3 and the rest stay at c_odd = 1.
It then enumerates all 969 transpositions of each of those 95
permutations and verifies none reaches c_odd = 5 (maximum reached is
3). So the second move of a hypothetical 9-move sorting sequence
cannot be a +2 move: contradiction. Hence d_t(rev) >= 10 and
TD(18) >= 10. The program also replays an explicit 10-move sorting
sequence for rev (one 0-move, nine +2 moves), so d_t(rev) = 10
exactly; only the >= 10 half is needed for the diameter bound.

Upper bound (CITED, not computed here). The brief records TD(15) = 9
(Eriksson et al.) and TD(n) <= TD(n-3) + 2 (Eriksson et al.), giving
TD(18) <= 11. These are cited constants, exactly as labelled; no
exhaustive S_18 certificate is claimed.

All arithmetic is exact integer arithmetic; the enumeration is
969 + 95*969 move evaluations, well under a second.
"""
import json
from itertools import combinations

N = 18
REV = tuple(range(N, 0, -1))
IDENT = tuple(range(1, N + 1))
# Explicit 10-move sorting sequence for REV, moves (i, j, k) 0-based
# half-open block swaps, found by the author's own pruned DFS and
# replayed/verified below move by move.
SORT10 = [(0, 1, 2), (0, 3, 11), (1, 10, 18), (0, 8, 10), (1, 9, 11),
          (2, 10, 12), (3, 11, 13), (4, 12, 14), (5, 13, 15),
          (6, 14, 16)]


def c_odd(p):
    n = len(p)
    ext = (0,) + p + (n + 1,)
    pos = [0] * (n + 2)
    for i, v in enumerate(ext):
        pos[v] = i
    f = [ext[pos[x] + 1] - 1 for x in range(n + 1)]
    seen = bytearray(n + 1)
    c = 0
    for x in range(n + 1):
        if not seen[x]:
            length = 0
            y = x
            while not seen[y]:
                seen[y] = True
                y = f[y]
                length += 1
            if length % 2 == 1:
                c += 1
    return c


def apply(p, i, j, k):
    return p[:i] + p[j:k] + p[i:j] + p[k:]


def all_moves(p):
    n = len(p)
    for i, j, k in combinations(range(n + 1), 3):
        yield apply(p, i, j, k)


def main():
    assert c_odd(IDENT) == N + 1 == 19
    assert c_odd(REV) == 1
    # Step 1: all moves of REV; collect the +2 moves (c_odd 1 -> 3).
    kids = []
    total = 0
    for q in all_moves(REV):
        total += 1
        cq = c_odd(q)
        assert cq in (1, 3), cq  # no move exceeds +2 here
        if cq == 3:
            kids.append(q)
    assert total == 969, total
    assert len(kids) == 95, len(kids)
    # Step 2: no +2 move exists from any kid (c_odd 3 -> 5 impossible).
    for q in kids:
        for r in all_moves(q):
            assert c_odd(r) <= 3
    # Hence no 9-move sorting sequence for REV (it would need +2 at
    # every step, including step 2): d_t(REV) >= 10, so TD(18) >= 10.
    # Step 3: replay the explicit 10-move sort; d_t(REV) = 10.
    p = REV
    expect = [3, 3, 5, 7, 9, 11, 13, 15, 17, 19]
    for (i, j, k), e in zip(SORT10, expect):
        p = apply(p, i, j, k)
        assert c_odd(p) == e
    assert p == IDENT
    print("d_t(reverse) = 10 exactly (lower bound exhaustive, "
          "10-move sort replayed); TD(18) >= 10 computed here.")
    print("TD(18) <= 11 CITED from brief (TD(15)=9 and "
          "TD(n)<=TD(n-3)+2, Eriksson et al.); not computed here.")
    print("Non-progress: reproduces the known range; TD(18) in "
          "{10, 11} remains open.")
    print(json.dumps({"interval": ["10", "11"]}))


if __name__ == "__main__":
    main()
