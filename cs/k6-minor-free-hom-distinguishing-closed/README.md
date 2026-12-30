# k6-minor-free-hom-distinguishing-closed — non-progress subcases (entry 563)

Own explicit definitions, explicitly non-progress; the posed
question — is the class of K6-minor-free graphs
homomorphism-distinguishing closed, catalogue known closed for
K_t-minor-free classes with t ≤ 5 — is untouched.  No closure
theorem, minor-structure argument, or counterexample is given.

Proved: homomorphisms include identities and compose
(`isHom_id`, `isHom_comp`); every map out of an edgeless graph is
a homomorphism (`isHom_edgeless`); homomorphisms into a complete
graph are exactly proper colourings (`isHom_complete_iff`); a
homomorphism is injective on a clique (`injOn_of_clique`), so a
clique has at most as many vertices as the codomain
(`card_clique_le`, `six_le_card_of_clique`), and no 6-clique maps
into a graph with no 6-clique (`no_clique_six_of_hom`); six
disjoint nonempty branch sets need at least six vertices
(`six_le_card_of_branchSets`), and singleton branch sets from a
6-clique give a K6 branch-set minor shadow
(`branchSets_of_clique`); homomorphism counts are at most all
maps (`homCount_le`), with equality for an edgeless domain
(`homCount_edgeless`); profile equality is reflexive, symmetric,
transitive and monotone in the test family (`profileEq_refl`,
`profileEq_symm`, `profileEq_trans`, `profileEq_mono`); scale
arithmetic (`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0 exact (1 non-matching tokenised result counted only),
all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 8 hits, path/repo only (dossier/data/atlas mirrors), no
`proofs/` path.  Verdict: non-duplicate, not crowded by exact
search, no proof on main by path metadata.  No
bodies/code/diffs/handoffs read, nothing copied or used.
Musemath-only regardless.  Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none for `isHom_comp`, exactly
[propext, Classical.choice, Quot.sound] for the other nine
printed theorems.
