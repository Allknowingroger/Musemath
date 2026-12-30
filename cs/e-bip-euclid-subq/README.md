# e-bip-euclid-subq — non-progress subcases (entry 554)

Own explicit definitions, explicitly non-progress; the posed
question — exact Euclidean bipartite matching in the plane in
truly subquadratic time, catalogue known Õ(n²) exact,
Õ(n^{1.5} log Δ) for integer coordinates (many-to-many),
near-linear (1+ε)-approximation — is untouched. No
subquadratic algorithm and no lower bound is given.

Proved: matching cost (sum of matched distances over a
bijection) is nonnegative (`cost_nonneg`); an optimal matching
exists (`exists_optimal`); nearest-neighbour distances sum to a
lower bound (`sum_le_cost_of_forall_le`) and a diameter bounds
the cost above (`cost_le_card_mul`); swapping two partners does
not increase the cost when the swapped pairing is no more
expensive (`cost_swap_le`, the uncrossing/exchange shadow);
translating both point sets preserves every matching cost
(`cost_translate`) and scaling them scales it (`cost_smul`);
if the point sets agree pointwise the identity matching has
cost zero and is optimal (`cost_id_eq_zero`, `cost_id_le`);
there are `n !` matchings (`card_matchings`) and `n * n`
candidate pairs (`card_pairs`), while keeping `k` candidates
per left point leaves at most `n * k` candidate edges
(`card_candidates_le`); subquadratic scale arithmetic
`n ^ 3 < (n ^ 2) ^ 2` for `n ≥ 2` (`cube_lt_sq_sq`);
`main_subcase`.

GitHub all-search exact ID/title metadata only:
non-duplicate, not crowded by exact search — upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(1 non-matching counted only), code 10 hits path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path, no proof on main by path metadata. No
bodies/code/diffs/handoffs read, nothing copied.
Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for all
fourteen printed theorems.
