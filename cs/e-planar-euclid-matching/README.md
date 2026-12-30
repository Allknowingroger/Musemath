# e-planar-euclid-matching — non-progress subcases (entry 572)

Own explicit definitions, explicitly non-progress; the posed
question — exact minimum-weight Euclidean perfect matching in
the plane in near-linear time (catalogue known: `Õ(n^{3/2})`
exact) — is untouched. No near-linear algorithm and no lower
bound is proved.

Proved: an optimal matching exists given one exists
(`exists_optimal`); nearest-neighbour lower bound
(`sum_nn_le_cost`) and diameter upper bound
(`cost_le_card_mul`); translation invariance (`cost_translate`)
and scaling (`cost_smul`); uncrossing shadow — if a point lies
on both segments `a--c` and `b--d`, each uncrossed pairing
costs no more than the crossed one (`uncross_le`); on a line
the adjacent pairing of four ordered points is cheapest
(`line_adjacent_le`); the cheapest of the three pairings of
four points is at most a third of the sum of all six pairwise
distances (`exists_pairing_le`); cost zero forces partners to
coincide (`eq_of_cost_eq_zero`); stability under moving every
point by at most `ε` (`abs_cost_sub_le`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims a partial
formalisation omitting algorithms, time bounds and Euclidean
lengths — title only seen, disclosed, no body read, nothing
used; all-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 10 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
review-crowded at exact-ID level, no proof on main by path
metadata. No bodies/code/diffs/handoffs read, nothing copied.
Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] or exactly [propext, Classical.choice, Quot.sound]
for the thirteen printed theorems.
