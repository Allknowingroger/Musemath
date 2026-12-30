# knuth-mod3-conjecture — non-progress subcases (entry 535)

Own explicit definitions, explicitly non-progress; Knuth's
conjecture (circuit size of MOD3 is exactly
`3n - 5 - [(n + r) ≡ 0 mod 3]`) is untouched (catalogue known:
upper bound `3n - 5 - [(n + r) ≡ 0]` for all `n`; lower bound
`2.5n - O(1)`; exact for `n ≤ 6` and `n = 7, r = 2` claimed). No
circuit is constructed and no lower bound is proved.

Proved, with `mod3Fn r x` meaning the number of true coordinates
of `x : Fin n → Bool` is congruent to `r` modulo `3`: weight at
most `n` (`weight_le`); all-false and all-true values
(`mod3Fn_const_false`, `mod3Fn_const_true`); permutation
invariance (`mod3Fn_comp_equiv`); flipping one coordinate changes
the weight by exactly one (`weight_flip`) and therefore always
destroys the property — full sensitivity (`not_mod3Fn_flip`,
`exists_flip_ne`); restriction to the first `n` coordinates
shifts the residue (`weight_succ`, `mod3Fn_succ`); the three
fibres are pairwise disjoint, cover the cube, and their
cardinalities sum to `2 ^ n` (`fibres_disjoint`, `fibres_cover`,
`card_fibres_sum`); every residue occurs when `n ≥ 2`
(`exists_mod3Fn`); arithmetic for the conjectured size formula
(`conjectured_window`, `conjectured_gap`). `main_subcase`
combines these.

Side probes (not formalised, knuth140_search.py): exact minimum
gate counts by BFS over sets of truth tables under own basis
AND/OR/NOT with constants free — `n = 2`: 2/4/1 for `r = 0/1/2`;
`n = 3`: 6/7/7 — above the conjectured formula, so the posed
problem's basis or normalisation differs from this shadow and
nothing is claimed from the comparison. With negated literals
also free: `n = 2`: 1/3/1 and `n = 3, r = 0`: 5 before two
larger BFS runs were OOM-killed and stopped (disclosed; not
rerun). Fibre counts are near-balanced (e.g. `n = 12`:
1366/1365/1365). No improved upper bound and no lower-bound
argument found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0 exact (100 tokenised non-matching results counted
only, titles not printed), all-GitHub exact-ID 0, exact-title
phrase 0, repositories 0 exact (1 non-matching counted only);
code 9 hits path/repo only (dossier/data/atlas mirrors), no
`proofs/` path. Non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless.
Nothing upstream.
