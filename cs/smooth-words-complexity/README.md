# smooth-words-complexity — non-progress subcases (entry 507)

Own explicit definitions, explicitly non-progress; whether the
number of smooth words of length `n` is `O(n^r)` with
`r = log 3 / log (3/2) = 2.709...` is untouched. No polynomial
counting bound is proved.

Proved: trimming a run-length list (dropping a leading/trailing
`1`) changes length and sum by at most two, keeps every remaining
entry, and is reversible up to an optional leading/trailing `1`
(`exists_trim_decomp` — the four-possibilities counting shadow for
recovering run lengths from a derivative). Run lengths sum to the
word length (`runs_sum`), each run has length at least one, and
there are at most as many runs as letters. Hence the derivative
has length at most `n`, entry sum between `n-2` and `n`, entries
in `1..2` for a no-triple word, length at least `(n-2)/2`
(`deriv_length_ge_of_noTriple`), and `n ≤ 2 * (number of runs)`.
The derivative of a smooth word is smooth; `main_subcase`
combines the length recursion with the reconstruction statement.

Side probes (not formalised, smooth112_search.py): exact counts
of smooth words by length `1..24`:
`2,4,6,10,14,18,26,34,42,50,62,78,94,110,126,142,162,186,218,250,282,314,346,378`
(extending the length `1..15` counts from CS15). Count/`n^r`
falls from `0.234` at `n=4` to `0.069` at `n=24`; doubling
exponents are `1.77–2.32` for `n=4..12`, below `r=2.709` at these
sizes. At `n=20` derivative lengths are `11/12/13`
(counts `8/140/102`), depths `5/6` (counts `154/96`). No upper
bound proof and no counterexample family found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (1 non-matching tokenised result counted only, title not
printed), all-GitHub exact-ID 0, exact-title 0, repositories 0
exact (1 non-matching counted only), code 10 hits path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path (no bodies read, nothing used or copied). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless. Nothing upstream.
