# permanent-deterministic-fptas — non-progress subcases (entry 567)

Own explicit definitions, explicitly non-progress; the posed
question — a deterministic FPTAS for the permanent of nonnegative
matrices (catalogue known: randomised FPRAS of
Jerrum–Sinclair–Vigoda 2004; deterministic approximations only
within exponential-type factors) — is untouched.  No deterministic
approximation algorithm, and no approximation guarantee beyond the
elementary bounds below, is given.

Proved: the permanent of a nonnegative matrix is nonnegative
(`per_nonneg`) and vanishes if a row is zero (`per_zero_row`);
scaling rows or columns multiplies the permanent by the product of
the scaling factors (`per_row_smul`, `per_col_smul`) — the
invariance behind Sinkhorn-type normalisation, so relative
approximation is unaffected by such normalisation; transpose
invariance (`per_transpose`); permanents of diagonal
(`per_diagonal`), all-ones (`per_one`, equal to `n !`) and rank-one
(`per_rankOne`) matrices; any single permutation term, in
particular the diagonal product, is a lower bound
(`perm_term_le_per`, `diag_prod_le_per`); the product of the row
sums is an upper bound (`per_le_prod_row_sum`), by expanding the
product; multiplicative approximation errors chain
multiplicatively (`approx_chain`); scale arithmetic
(`scale_window`: `n ! ≤ n ^ n` and Bernoulli
`1 + n * ε ≤ (1 + ε) ^ n`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0 exact (4
non-matching counted only); code search 10 hits, path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path.  Verdict: non-duplicate, not crowded by exact
search, no proof on main by path metadata.  No
bodies/code/diffs/handoffs read, nothing copied or used.
Musemath-only regardless.  Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for the fourteen
printed theorems.
