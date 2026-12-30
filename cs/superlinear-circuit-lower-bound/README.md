# superlinear-circuit-lower-bound — non-progress subcases (entry 532)

Own explicit definitions, explicitly non-progress; a superlinear
circuit lower bound for an explicit polynomial-time function is
untouched (catalogue known: no superlinear bound known, best
explicit `B₂` lower bound `3.1n - o(n)`, claimed `4n - O(log n)`
unrefereed). No explicit hard function and no gate-elimination
argument is formalised.

Proved: Boolean functions on `n` variables number `2^(2^n)`
(`card_boolFn`), input assignments `2^n` (`card_inputs`); generous
circuit descriptions — `s` gates each choosing one of three types
and two wires among `n + s` — number `(3 * (n + s)^2)^s`
(`card_description`); the counting (Shannon) shadow: fewer
descriptions than functions leaves some function undescribed
(`exists_not_described`, `le_of_describes_all`, `exists_needs_gate`)
— but that function is not explicit, which is exactly why counting
does not settle the posed question; restriction basics and equality
of restrictions for a function independent of the fixed coordinate
(`restrict_apply`, `restrict_eq_of_indep`); depth capacity `2^d`
strictly monotone (`pow_two_strictMono`); the arithmetic gap
`31n < 40n` (catalogue constants scaled by ten) and `4n < n^2` for
`n > 4` (`constants_lt`, `linear_lt_quadratic`,
`four_mul_lt_of_superlinear`); the gate-elimination scale shadow:
killing at most `k` gates per restriction bounds size by `k * n`,
still below `n^2` eventually (`size_le_of_elimination`,
`elimination_not_superlinear`); parity and all-true anchors
(`parity_cons_true`, `parity_cons_false`, `allTrue_eq_true_iff`).
`main_subcase` combines these.

Side probes (not formalised, circuit137_search.py): the counting
threshold where descriptions reach `2^(2^n)` is about `s = 71` at
`n = 10`, `2687` at `n = 16` and `7.9 × 10^7` at `n = 32`, so a
linear `5n` size is a vanishing fraction of what counting forces
for most functions; exact reachable-function counts over
AND/OR/NOT/XOR: at `n = 3`, sizes ≤ 1/2/3 reach 15/109/256 of 256
functions (parity needs 2 gates, majority 3, AND 2); at `n = 4`,
sizes ≤ 1/2/3/4 reach 26/429/30904/65536 of 65536. No superlinear
lower bound for an explicit polynomial-time function found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
1 open review issue whose title claims the result proved in an
external note with a merged credited port — title only seen,
disclosed, no body read, nothing used; all-GitHub exact-ID 0,
exact-title 0, repositories 1 name-similar hit counted by name only
(3 non-matching counted only); code 10 hits path/repo only
(dossier/data/atlas mirrors), no `proofs/` path. Review-crowded at
exact-ID level, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
