# tree-evaluation-in-l — non-progress subcases (entry 576)

Own explicit definitions, explicitly non-progress; the posed
question — whether tree evaluation is in logspace (catalogue
known: space `O(log n * log log n)`, Cook–Mertz; catalytic
variants) — is untouched. No logspace algorithm or lower bound
is proved.

Proved: evaluation equations (`eval_leaf`, `eval_node`), value
range preservation when the operation preserves values below `k`
and every leaf is below `k` (`eval_lt`), evaluation congruence
(`eval_congr`), size positive (`size_pos`), full binary tree
counting `size + 1 = 2 * leaves`
(`size_add_one_eq_two_mul_leaves`), height below size
(`height_lt_size`), size at most exponential in height
(`size_add_one_le_two_pow_height_add_one`), Sethi–Ullman register
number positive (`reg_pos`) and at most `height + 1`
(`reg_le_height_add_one`), complete trees have height `h`, size
`+ 1 = 2 ^ (h + 1)` and register number exactly `h + 1`
(`height_complete`, `size_complete_add_one`, `reg_complete`),
combs have height `n` but register number at most two
(`height_comb`, `reg_comb_le_two`), an `s`-bit memory has
exactly `2 ^ s` configurations (`card_configs`), scale
arithmetic separating `log n` from `log n * log log n`
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0 exact (5 non-matching counted only); code search 12 hits,
path/repo only (upstream statement path, dossier/data/atlas and
external mirrors), no `proofs/` path. Verdict: non-duplicate,
not crowded by exact search, no proof on main by path metadata.
No bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the eighteen printed
theorems.
