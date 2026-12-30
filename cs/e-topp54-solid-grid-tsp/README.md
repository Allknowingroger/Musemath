# e-topp54-solid-grid-tsp — non-progress subcases (entry 550)

Own explicit definitions, explicitly non-progress; the
complexity of TSP (shortest covering tour) in solid grid
graphs is untouched. No polynomial algorithm and no hardness
proof is given. Catalogue known: polynomial for thin grid
graphs; Hamiltonicity polynomial (Umans–Lenhart).

Proved: grid adjacency symmetric and irreflexive
(`gridAdj_symm`, `not_gridAdj_self`) and flips the chessboard
colouring (`colour_ne_of_gridAdj`); neighbours lie in an
explicit four-element finset, so degree at most four
(`mem_neighFinset_of_gridAdj`, `card_neighFinset_le_four`);
colour along a properly coloured chain is determined by
position parity (`colour_eq_of_adj_chain`), so a properly
two-coloured closed tour has even length
(`even_of_closed_tour`); tour length at least the number of
distinct vertices visited (`le_of_forall_lt`) and the
spanning-tree doubling scale `2 * (n - 1)` (`tour_scale`);
rectangles have `w * h` cells (`card_rectangle`); Manhattan
triangle inequality (`manhattan_triangle`); ordered adjacent
pairs at most `4 * s.card` (`card_ordered_adj_le`) and the
edge scale `m ≤ 2 * n` (`edges_le_two_mul`); `main_subcase`.

GitHub all-search exact ID/title metadata only:
non-duplicate, not crowded by exact search — upstream 0,
all-GitHub 0, exact-title 0, repositories 0, code 12 hits
path/repo only (upstream statement paths, dossier/data/atlas
mirrors), no `proofs/` path, no proof on main by path
metadata. No bodies read, nothing copied. Musemath-only
regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms standard subsets as
printed in the Lean file.
