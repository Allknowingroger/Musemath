# vertex-enumeration-polytopes — non-progress subcases (entry 577)

Own explicit definitions, explicitly non-progress; the posed
question — whether the vertices of a bounded polyhedron given
by inequalities can be enumerated in output-polynomial time
(catalogue known: open for polytopes; NP-hard for unbounded
polyhedra, Khachiyan et al. 2008) — is untouched. No
output-polynomial algorithm or lower bound is proved.

Proved: feasible sets of linear inequality systems are convex
(`feas_convex`, `feas_midpoint`), adding a constraint only
shrinks the feasible set (`feas_add_constraint_le`), a redundant
constraint does not change it (`feas_redundant`), nonnegative
scaling of right-hand sides (`feas_smul`), vertices as extreme
points have no nontrivial midpoint representation
(`vertex_midpoint_eq`), binary points of the cube are vertices
(`binary_isVertex_cube`, `binary_mem_isVertex`) and number
exactly `2 ^ d` (`card_binary_cube`) although the cube has
`2 * d` constraints, the origin and unit points are simplex
vertices (`zero_isVertex_simplex`, `single_isVertex_simplex`),
candidate bases number `Nat.choose m d` (`card_bases`),
feasible bases at least as many as the vertices they surject
onto (`card_vertices_le_card_bases`), a repeat-free enumeration
covering all vertices is at least as long as the vertex count
(`card_le_length_of_enumeration`), `2 ^ d ≤ Nat.choose (2 * d) d`
(`two_pow_le_choose_two_mul`), scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims the formal
statement omits output-polynomial complexity and boundedness —
title only seen, disclosed, no body read, nothing used;
all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(3 non-matching counted only); code search 9 hits, path/repo
only (dossier/data/atlas mirrors), no `proofs/` path. Verdict:
review-crowded at exact-ID level, no proof on main by path
metadata. No bodies/code/diffs/handoffs read, nothing copied.
Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for the
seventeen printed theorems.
