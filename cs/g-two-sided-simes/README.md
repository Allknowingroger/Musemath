# g-two-sided-simes — non-progress subcases (entry 587)

Own explicit definitions, explicitly non-progress; the posed
question — the two-sided Simes inequality for all Gaussian
correlations (catalogue known: true for m ≤ 3 and under
MTP2-type conditions) — is untouched. No probability bound,
Gaussian comparison or counterexample is proved.

Proved: count form of the Simes rejection event
(`countLE`, `threshold`, `SimesReject`); count at most `m` and
monotone in the threshold (`countLE_le`, `countLE_mono`);
thresholds monotone in `k`, at most `α`, and at least the
Bonferroni threshold `α / m` (`threshold_mono`,
`threshold_le_alpha`, `bonferroni_le_threshold`); a Bonferroni
rejection is a Simes rejection (`reject_of_bonferroni`);
rejection monotone in the level (`reject_mono_alpha`); rejection
forces some p-value at most `α`
(`exists_le_alpha_of_reject`); no rejection when every p-value
exceeds `α` (`not_reject_of_forall_gt`); rejection at level at
least one for p-values in range (`reject_of_alpha_ge_one`);
permutation invariance (`countLE_perm`, `reject_perm`);
two-sided sign-flip invariance (`two_sided_sign_flip`);
correlation bound `|ρ| ≤ 1` from `ρ ^ 2 ≤ 1`
(`abs_corr_le_one_of_sq_le`); threshold scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 9 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main
by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for the sixteen
printed theorems.
