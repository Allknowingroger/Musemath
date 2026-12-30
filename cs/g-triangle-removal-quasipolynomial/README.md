# g-triangle-removal-quasipolynomial — non-progress subcases (entry 566)

Own explicit definitions, explicitly non-progress; the posed
question — a quasipolynomial bound for the triangle removal lemma
(catalogue known: tower of height `O(log 1/ε)`, Fox 2011; lower
bound `ε ^ Ω(log 1/ε)`, Behrend) — is untouched.  No
quasipolynomial (or any) upper bound for the removal lemma is
given.

Proved: pairwise disjoint members of a family each force a
distinct element of any hitting set
(`card_le_card_of_pairwiseDisjoint_hitting`), so pairwise
edge-disjoint triangles each force a distinct deleted edge; one
chosen element per member always hits the family
(`exists_hitting_card_le`), so deleting one edge per triangle
suffices; the resulting deletion sandwich (`hitting_sandwich`:
for edge-disjoint triangles the minimum deletion number equals
the number of triangles); a bipartite graph is triangle-free
(`bipartite_no_triangle`); at most `n choose 3` triangles on `n`
vertices (`card_triangles_le`); the Ruzsa–Szemerédi core — a
progression-free set `A ⊆ ZMod p` forces every tripartite
triangle to the form `(x, x + a, x + 2a)` (`rs_triangle_form`),
the parametrisation is injective
(`rs_parametrisation_injective`), there are exactly `p * |A|`
such triangles (`rs_triangle_count`), and the exact density
identity `δ ^ 2 = (|A| / 3) * ε` for deletion density
`δ = |A| / (9p)` and triangle density `ε = |A| / (27 p ^ 2)`
(`rs_density_identity`), with both densities small when
`|A| ≤ p` (`rs_density_bounds`); quasipolynomial scale arithmetic
(`quasipolynomial_scale`, `quasipolynomial_le`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0 exact (21 non-matching tokenised results counted
only), all-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 10 hits, path/repo only (dossier/data/atlas mirrors
and an own Musemath mention), no `proofs/` path.  Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata.  No bodies/code/diffs/handoffs read, nothing
copied or used.  Musemath-only regardless.  Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] or [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the thirteen printed
theorems.
