# yang-maximal-eigenvalue-k-electron-density-matrix — non-progress subcases (entry 600)

Left to Solve chemistry iteration 10. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (Yang's
bound on the largest eigenvalue of a `K`-electron density matrix;
catalogue known: Yang proved `K = 2`, December 2026 preprints prove
`K = 3` and `K = 4` at every size, every `K` when `M ≤ 14`,
`N ≤ 8` or `M = N + 2`, and every fixed `K` when `N - K` and
`M - N` exceed a non-explicit threshold; smallest open cases
`(K, N, M) = (5,10,16), (5,12,16), (7,12,16), (6,12,18)`), which
is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–9 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 exact (1 non-matching counted only),
all-of-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 14 hits, path/repo only, exact-ID paths being the upstream
statement path, a variant reduction path
`reductions/yang-maximal-eigenvalue-k-electron-density-matrix.R1.lean`
on upstream main, and a dossier mirror, so no `proofs/` path by
that metadata. Verdict: **variant-crowded at reduction level, no
exact-ID issue, no proof on main by path metadata**;
Musemath-only regardless. No bodies/code/diffs/handoffs read or
used, no rate limit hit.

Deep search (`yang10b_search.py`): exact `K`-RDM largest
eigenvalues (trace normalised to `C(N,K)`) for random Gaussian
wavefunctions, 20 trials each — mean/max `0.689/0.730` at
`(N,M,K) = (6,10,2)`, `0.630/0.689` at `(6,10,3)`,
`0.601/0.639` at `(8,12,3)`, `0.576/0.594` at `(8,12,4)`, all
below the single-Slater-determinant value exactly `1` (trace
`C(N,K)` in every case). Paired (BCS-like) equal superpositions
condense above one: largest eigenvalue `1.8, 2.0, 2.5` for
`(p,q) = (3,5), (4,6), (5,8)` pairs at `K = 2`. At the smallest
open scale `(K,N,M) = (5,10,16)`, random wavefunctions gave
largest eigenvalue about `0.230–0.232` against trace `252` by
power iteration. Disclosure: a first probe (`yang10_search.py`)
timed out at 280s with no output and was replaced by the bounded
complement-enumeration version above. No Yang bound for any new
case and no counterexample found.

Proved in `YangSubcases.lean`: for an abstract nonnegative
eigenvalue family, trace nonnegative, every eigenvalue at most
the trace (the trivial bound), trace at most `m * B` under a
uniform eigenvalue bound `B`, some eigenvalue at least the
average, the counting/Markov bound
`#{i : t < λ i} * t < trace`, a majority eigenvalue
(`> trace/2`) is unique and exceeds the rest of the spectrum
combined, condensation fraction at most one, and a
Rayleigh-quotient shadow (weighted average between `0` and `B`).
Slater shadow: `C(N,K)` unit eigenvalues have trace `C(N,K)`.
Gram-matrix Cauchy--Schwarz in squared form and Gram trace
nonnegative. Subset-counting identity behind partial traces
`C(M,N) * C(N,K) = C(M,K) * C(M-K,N-K)`, particle--hole trace
symmetry, `2 * C(N,2) = N * (N-1)`, exact open-case traces
`C(10,5) = 252`, `C(12,5) = C(12,7) = 792`, `C(12,6) = 924`
with subset counts `C(16,5) = 4368`, `C(16,7) = 11440`,
`C(18,6) = 18564`, scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem10.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for seventeen printed
theorems and none for `open_case_traces`. Early runs
proof-script errors only (`sum_lt_sum` argument form,
`Nat.choose_mul` argument, even-product divisibility form,
deprecated `push_neg`, unused-variable warnings), fixed with no
statement weakening, those runs' sorryAx not claimed; lake by
elan path from the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
