# Random RNA maximum base pairs (Nussinov constant) — bounded block bound

Certified enclosure, explicitly **non-progress** against the brief's
target (`L > 0.30` and/or `U < 0.49`):

    1032651433/4026531840 = 0.2564617576... <= beta <= 1/2

where `beta = lim_n E[N(X_n)]/n = sup_n E[N(X_n)]/n`, `N(x)` is the
maximum number of noncrossing base pairs `(i,j)` with `j-i-1 >= 3`
(minimum hairpin loop 3) and `{x_i,x_j} in {{A,U},{G,C},{G,U}}`, and
`X_n` is uniform on `{A,C,G,U}^n`.

## Argument

- Lower bound: superadditivity (stated in the brief) gives
  `beta >= E[N(X_L)]/L` for every block length `L`.  `run.py` computes
  `sum_x N(x) = 4130605732` over **all** `4^15` strings of length 15
  exactly, so `beta >= 4130605732/(15*4^15) = 1032651433/4026531840`.
  This exceeds the brief's length-11 enumeration value
  `10143452/(11*4^11) = 0.21985...` only because the block is longer;
  it does not reach 0.30 and no progress over existing open work is
  claimed (10 open PRs on this problem, duplicate-disclosed).
- Upper bound: pairs in a structure are disjoint, so `N(x) <= n/2`
  and `beta <= 1/2`.  This is the brief's trivial bound, not improved.

## Exact enumeration

Bitset DP over all strings simultaneously.  The first 4 letters are
fixed per chunk; the remaining 11 range over all `4^11` strings.
For each interval `[i,j]` and threshold `t`, a bitset over the chunk
records exactly the strings with `N` on `[i,j]` at least `t`, via the
recurrence: position `i` unpaired, or paired with some `k >= i+4`
compatible with `i`, contributing `1 + N(i+1..k-1) + N(k+1..j)`.
Compatibility bitsets are built exactly from base-4 digit patterns.
Chunks are paired by the letter permutation `A<->C, G<->U`, which
preserves compatibility (`AU->CG`, `GC->UA`, `GU->UG`) and hence `N`,
and has no fixed letter, so each computed chunk total is doubled.
`sum_x N(x)` per chunk is `sum_t popcount(B[0][14][t])`.

Sanity check inside `run.py`: the same code at length 11 reproduces
the brief's exact enumeration sum `10143452`.

Stdlib only, exact integer arithmetic, about 45 s.
