# TD(18) in [10, 11] — certified lower bound, cited upper bound (non-progress)

**Explicitly non-progress.** The brief already records
10 <= TD(18) <= 11, with TD(18) in {10, 11} open (only TD(18) among
n <= 19 undetermined, per Silva et al. as cited in the brief). This
contribution independently certifies the lower bound 10 by exact
exhaustive enumeration and cites the upper bound 11 from the brief.
It does not determine TD(18), exhibits no permutation at distance 11,
and gives no exhaustive S_18 certificate.

## Method (lower bound, computed in run.py)

Quantity: TD(18) = max over pi in S_18 of d_t(pi), the block
transposition distance to the identity. Witness: the reverse
permutation rev = [18, 17, ..., 1].

c_odd(pi) is the number of odd cycles of the Bafna–Pevzner cycle
graph, computed in run.py as the odd cycles of the map
x -> ext[pos(x)+1] - 1 on {0, ..., 18}, ext = [0, pi_1..pi_18, 19].
The identity has c_odd = 19; rev has c_odd = 1 (one 19-cycle).
Standard theory, also stated in the brief's verification contract:
one transposition changes c_odd by -2, 0 or +2. A 9-move sorting of
rev would therefore need a +2 change at every move.

run.py enumerates, in exact integer arithmetic, all C(19,3) = 969
transpositions of rev: exactly 95 reach c_odd = 3, the other 874 stay
at c_odd = 1. It then enumerates all 969 transpositions of each of
those 95 permutations and verifies that none reaches c_odd = 5 (the
maximum reached is 3). So after any first +2 move, no second +2 move
exists, and no 9-move sorting sequence for rev exists:
d_t(rev) >= 10, hence TD(18) >= 10. run.py also replays an explicit
10-move sorting sequence for rev (c_odd path 1,3,3,5,7,...,19; found
by the author's own pruned DFS), so d_t(rev) = 10 exactly.

## Upper bound (cited, not computed)

TD(18) <= 11 is cited from the brief: TD(15) = 9 and
TD(n) <= TD(n-3) + 2 (Eriksson et al.). No part of the upper bound is
computed here; it is a labelled cited constant, and the interval
[10, 11] is exactly the previously known range.

## Error analysis / limitations

There is no floating point and no approximation: the lower-bound
argument is a finite exhaustive check (969 + 95*969 = 93,024 move
evaluations, under a second, standard library only) plus the cited
c_odd change lemma (-2/0/+2), which is part of the brief's own
contract. The only non-computed inputs are that lemma and the cited
upper bound. A bounded search for genuine progress (structured and
random permutations with c_odd <= 3, plus hill-climbing from rev,
testing sortability in 10 moves by pruned DFS) found no permutation
at distance 11; that search is heuristic, is not part of run.py, and
nothing is claimed from it.

## Crowding disclosure

When leased, the desk reported 1 open PR (#410) and 3 handoff notes
for this problem. Handoff/review bodies were not read or used, no
upstream code was read or copied, and no Builds-on is claimed. The
reverse-permutation witness and the c_odd argument are standard
(Elias–Hartman lower bound floor((n+1)/2)+1, as recorded in the
brief); the enumeration and the 10-move sequence here are the
author's own.
