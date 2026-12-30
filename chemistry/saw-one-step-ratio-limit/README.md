# saw-one-step-ratio-limit — non-progress subcases (entry 599)

Left to Solve chemistry iteration 9. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (does the
count of polymer chains grow by a steady factor at each added
monomer in three dimensions? catalogue known: `c_{n+2} / c_n → μ²`
in every dimension `d ≥ 2`, Kesten 1963; the one-step limit is
proved for `d ≥ 5`, a proof for `d = 2` was posted on
21 December 2026 and has not been refereed, and `d = 3, 4` are
unproved), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–8 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 12 hits, path/repo only, exact-ID
paths being the upstream statement path and a dossier mirror, so
no `proofs/` path by that metadata. Verdict: **non-duplicate, not
crowded by exact search, no proof on main by path metadata**;
Musemath-only regardless. No bodies/code/diffs/handoffs read or
used, no rate limit hit.

Deep search (`saw9_search.py`): exact 3D self-avoiding walk counts
by DFS (first step fixed, factor 6) to `n = 13`:
1, 6, 30, 150, 726, 3534, 16926, 81390, 387966, 1853886,
8809878, 41934150, 198842742, 943974510. One-step ratios
oscillate, `c_12/c_11 ≈ 4.7418`, `c_13/c_12 ≈ 4.7473`, two-step
square roots decrease `4.7508, 4.7446` at `n = 12, 13`, and
`c_n^{1/n}` decreases to about 4.902 at `n = 13`, all consistent
with a connective constant near 4.68–4.69 approached from above,
with no proof of one-step convergence. Exact 2D counts to
`n = 17` show the same oscillation (ratios about 2.69). Rosenbluth
growth estimates of `μ` were 4.800/4.748/4.725 at
`n = 30/60/100`. Disclosure: the first run double-counted `c_1`
(12 instead of 6, and 8 instead of 4 in 2D) by presetting it
before the DFS added it; counts for `n ≥ 2` were unaffected, the
script was corrected, and the figures above use the corrected
`c_1`. No convergence proof and no counterexample found.

Proved in `SawSubcases.lean`: Manhattan distance
nonnegative/symmetric/triangle inequality; steps symmetric, never
reflexive, and change the coordinate sum by exactly one in
absolute value (bipartition parity); the origin has exactly six
neighbours; displacement along a walk at most its number of
steps; translation preserves walks and self-avoidance; a
self-avoiding walk never immediately backtracks. For an abstract
positive submultiplicative count sequence with `c 0 = 1`:
`c (k*n) ≤ c n ^ k` (Fekete shadow), `c n ≤ c 1 ^ n`, log-counts
subadditive, consecutive one-step ratios multiply to the two-step
ratio, the smaller/larger of two consecutive ratios brackets the
square root of the two-step ratio, extension-bound ratio shadows,
and if the one-step ratio tends to `L` while the two-step ratio
tends to `μ²` then `L² = μ²`. Exact enumerated ratio bounds
`4.74 < c_12/c_11, c_13/c_12 < 4.75` and two-step bounds between
`4.74²` and `4.75²`; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem9.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] or subsets ([propext] or
[propext, Quot.sound]) for all twenty-four printed theorems.
Early runs proof-script errors only (interval_cases bounds,
DecidablePred for the neighbour filter, displacement induction
form, translation renaming, missing `c 0 = 1` hypothesis added to
the count-sequence structure, field_simp side conditions,
positivity after `set`, tendsto-unique name, natural-division
parsing of exact ratios, abs case-split sign constraints), fixed
with no statement weakening beyond that disclosed hypothesis;
those runs' sorryAx not claimed; lake by elan path from the main
snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
