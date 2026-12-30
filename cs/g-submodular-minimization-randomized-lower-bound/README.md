# g-submodular-minimization-randomized-lower-bound — non-progress subcases (entry 580)

Own explicit definitions, explicitly non-progress; the posed
question — whether randomised algorithms for submodular function
minimisation need a superlinear number of value-oracle queries
(catalogue known: `Ω(n log n)` deterministic lower bound,
Chakrabarty et al.; upper bound `Õ(n²)`) — is untouched. No query
lower bound, randomised or otherwise, and no minimisation
algorithm is proved.

Proved: submodularity is diminishing returns (`diminishing`);
modular functions are submodular (`modular_submodular`), as are
constant functions (`const_submodular`), sums
(`add_submodular`), nonnegative scalings (`smul_submodular`),
modular perturbations (`add_modular_submodular`), complements
(`compl_submodular`), restrictions (`inter_submodular`) and
translations (`union_submodular`); a minimiser exists
(`exists_minimizer`) and is locally optimal under single-element
toggles (`local_opt_of_minimizer`); unions and intersections of
minimisers are minimisers (`union_minimizer`,
`inter_minimizer`, `exists_minimizers_le_and_ge`); there are
`2 ^ n` candidate sets (`card_candidates`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims the open
superlinear randomised query lower bound is replaced by linear
counting bounds — title only seen, disclosed, no body read,
nothing used; all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 9 hits, path/repo only (dossier/data/atlas
mirrors), no `proofs/` path. Verdict: review-crowded at exact-ID
level, no proof on main by path metadata. No
bodies/code/diffs/handoffs read, nothing copied. Musemath-only
regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] for `scale_window` and exactly
[propext, Classical.choice, Quot.sound] for the other sixteen
printed theorems.
