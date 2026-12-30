# g-symmetric-binary-perceptron-algorithmic-threshold — non-progress subcases (entry 583)

Own explicit definitions, explicitly non-progress; the posed
question — the algorithmic threshold for the symmetric binary
perceptron (catalogue known: algorithms reach density of order
`κ ^ 2` type scale, with overlap-gap evidence against low-degree
and online algorithms) — is untouched. No algorithm, threshold,
overlap-gap property or lower bound is proved.

Proved: binary coordinates have absolute value and square one
(`binary_abs`, `binary_sq`); negating the weights negates every
field and preserves solutions (`field_neg`, `solution_neg`);
solutions are monotone in the margin and under deleting patterns
(`solution_mono_margin`, `solution_of_subfamily`); a negative
margin has no solution when a pattern exists
(`no_solution_of_neg_margin`); zero patterns are satisfied by
every binary weight at nonnegative margin
(`solution_zero_patterns`); scaling patterns scales the margin
(`solution_smul_patterns`); permuting coordinates preserves
fields (`field_perm`); flipping one coordinate changes each
field by `-2 * w j * x i j` (`field_flip`); fields are bounded
by the pattern `ℓ¹` norm (`abs_field_le`); violation energy is
nonnegative and vanishes exactly within the margin
(`energy_nonneg`, `energy_eq_zero_iff`); sign configurations
number `2 ^ n` (`card_signs`); overlap equals `n` minus twice
the disagreement count and self-overlap is `n` (`overlap_eq`,
`overlap_self`); a global energy minimum over binary weights
exists (`exists_energy_min`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 9 hits, path/repo only (dossier/data/atlas
mirrors), no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata. No
bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen in this problem's search. Musemath-only
regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all twenty
printed theorems.
