# g-l1-low-rank-constant-factor — non-progress subcases (entry 559)

Own explicit definitions, explicitly non-progress; the posed
question — a constant-factor entrywise `ℓ₁` rank-`k`
approximation algorithm with variable `k`, catalogue known
`poly(k)·log` factors (Song–Woodruff–Zhong) — is untouched.
No algorithm and no lower bound is given.

Proved: entrywise `ℓ₁` norm/distance basics
(`l1Norm_nonneg`, `l1Dist_nonneg`, `l1Dist_self`,
`l1Dist_symm`, `l1Dist_triangle`, `abs_entry_le_l1Dist`,
`exists_row_le_average`, `l1Norm_add_le`, `l1Norm_smul`);
`ℓ₂` mass at most the square of the `ℓ₁` mass
(`sum_sq_le_l1Norm_sq`); factorisation-rank basics
(`rankLE_zero_iff`, `rankLE_mono`, `rankLE_add`,
`rankLE_smul`, `rankLE_transpose`, `rankLE_one_outer`); the
zero matrix is the unique rank-zero approximant, with error
exactly `‖A‖₁` (`l1Dist_eq_l1Norm_of_rankLE_zero`);
constant-factor errors chain additively (`error_chain`);
any fixed constant is eventually below `k`
(`const_lt_nat`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 9 hits, path/repo only (dossier/data/atlas
mirrors), no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata.
No bodies/code/diffs/handoffs read, nothing copied or used.
Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all sixteen printed theorems.
