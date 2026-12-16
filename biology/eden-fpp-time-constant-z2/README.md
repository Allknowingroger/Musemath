# Eden / Richardson FPP time constant: certified mu <= 637/1000 (non-progress)

Claim: `3/10 <= mu <= 637/1000`, where `mu` is the time constant of
exponential (Exp(1) edge weights) first-passage percolation on Z^2.

**This is explicitly not progress.** The problem brief quotes the record
`0.30 <= mu <= 0.503` (Alm & Parviainen 2002). The lower endpoint `3/10`
here is that cited record, not reproved. The upper endpoint `637/1000 =
0.637` proved below is weaker than the record `0.503`. The value of the
submission is a small, exactly verified finite-strip certificate of the
kind the brief describes, at a modest strip width.

## Upper bound proof

Restrict paths to the strip of rows `y in {-1, 0, 1}` and consider one
block: the rectangle `0 <= x <= 7`, `|y| <= 1`, with passage time
`T_block` = minimum path passage time from `(0,0)` to `(7,0)` inside the
rectangle. Translating the block by `(7k, 0)` for `k = 0, ..., n-1` and
concatenating the block paths gives a walk from `(0,0)` to `(7n, 0)`, so
`T(0, 7n e_1) <= sum_k T_block,k`. Taking expectations (no independence
is needed; adjacent blocks may share boundary-column edges) and dividing
by `7n`, the definition `mu = lim T(0, m e_1)/m` gives

    mu <= E[T_block] / 7.

It remains to bound `E[T_block]`. Grow the infected set `S` inside the
rectangle from `{(0,0)}`: each boundary edge carries an Exp(1) clock, so
from a set `S` not containing the target `(7,0)`, the waiting time to
the next infection is Exp(R) with `R` the total number of boundary
edges, and the next infected vertex is `v` with probability `m_v / R`,
where `m_v` is the number of boundary edges from `S` to `v` (competing
exponentials / memorylessness). Hence, writing `E[S]` for the expected
remaining time to infect the target,

    E[S] = 1/R + sum_v (m_v/R) E[S + v],    E[S] = 0 if (7,0) in S.

Consequently any function `U` with `U[S] = 0` when `(7,0) in S` and
`U[S] >= 1/R + sum_v (m_v/R) U[S+v]` for all other reachable `S`
satisfies `E[T_block] = E[{(0,0)}] <= U[{(0,0)}]`, by induction on the
number of vertices outside `S`.

## What run.py checks

`run.py` (stdlib only, about 11 s) enumerates all 180,999 reachable
non-target infected sets of the 24-vertex rectangle. A floating-point DP
computes `E[S]` approximately (`E[{(0,0)}] = 4.457893...`) and proposes
the candidate supersolution
`U[S] = (ceil(10^6 E_float[S]) + 2 * #{vertices outside S}) / 10^6`.
The floats are then discarded as evidence: the program verifies, in
exact integer arithmetic, for every reachable `S`,

    R * U_int[S] >= 1_000_000 + sum_v m_v * U_int[S+v]

(`U_int = 10^6 U`, and `U_int = 0` for the move that infects the target;
worst slack observed: 4, in scaled units). Finally it checks
`U_int[{(0,0)}] = 4_457_940 <= 7 * 637_000`, so
`mu <= E[T_block]/7 <= U[{(0,0)}]/7 = 0.636849... <= 637/1000`.

## Disclosure

Duplicate-disclosed, non-progress: 10 open pull requests on this problem
at lease time (#195, #203, #208, #241, #279, #285, #327, #331, #334,
#345), which may contain far stronger bounds. Handoff/review bodies were
not read or used, no upstream code was read or copied, and there is no
Builds-on. The work above was written independently from the problem
brief.
