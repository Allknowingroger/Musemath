# e-topp77-zipper — non-progress subcases (entry 586)

Own explicit definitions, explicitly non-progress; the posed
question — zipper unfoldings of convex polyhedra (catalogue
known: the edge-restricted version is false for some polyhedra;
all 92 Johnson solids have Hamiltonian edge unfoldings,
Dec 2026) — is untouched. No unfolding theorem, non-overlap
statement or counterexample is proved.

Proved: Hamiltonian-path basics in an abstract adjacency
relation (`ham_nodup`, `ham_mem_iff`, `ham_isChain`,
`ham_length_eq_card`, `ham_adjacencies`); paths survive tail,
drop, take and mapping (`path_tail`, `path_drop`, `path_take`,
`path_map`); complete graphs and the successor range have
Hamiltonian paths (`complete_isChain`, `complete_ham`,
`range_succ_isChain`); Euler cut-count arithmetic — cutting a
dual spanning tree (`F - 1` cuts) leaves `V - 1` uncut edges
(`euler_edges`, `uncut_eq_vertices_sub_one`, `cut_add_uncut`);
explicit Hamiltonian paths for the cube, octahedron and
tetrahedron graphs (`cube_ham`, `octa_ham`, `tetra_ham`);
factorial scale bound (`factorial_le_pow_self`); cube scale
arithmetic (`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 12 hits, path/repo only (upstream statement
path, dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main
by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the eighteen printed
theorems.
