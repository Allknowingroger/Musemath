# e-dyn-mincut — non-progress subcases (entry 557)

Own explicit definitions, explicitly non-progress; the posed
question — exact fully dynamic global min cut with
polylogarithmic update time, catalogue known `n ^ o(1)`
deterministic exact for small cuts and pseudo-deterministic
polylog update with `Õ(n)` query — is untouched. No dynamic
algorithm and no lower bound is given.

Proved: cut values of nonnegative weights are nonnegative
(`cut_nonneg`), vanish on the empty and full sets
(`cut_empty`, `cut_univ`), are unchanged under complementation
for symmetric weights (`cut_compl`), and a singleton cut is
the weighted degree (`cut_singleton`); cut values add over
weight functions (`cut_add`), are monotone in the weights
(`cut_mono`) and submodular in the set (`cut_submodular`); a
single directed edge contributes exactly when it crosses the
cut (`cut_edgeWeight`), so one undirected edge update of size
`δ` changes every cut value by `δ` if it separates the
endpoints and by `0` otherwise (`cut_update`); hence the
global min-cut value is nonnegative (`minCutValue_nonneg`),
at most every weighted degree (`minCutValue_le_degree`),
monotone in the weights (`minCutValue_mono`), and moves by at
most `|δ|` under one edge insertion or deletion
(`minCutValue_update_abs_le`, the update-stability shadow);
scale arithmetic `k ^ 3 < 2 ^ k` for `k ≥ 10`
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 11 hits, path/repo only (upstream statement
path, dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main
by path metadata. No bodies/code/diffs/handoffs read, nothing
copied or used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all sixteen printed theorems.
