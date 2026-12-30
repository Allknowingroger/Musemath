# g-conforti-cornuejols — non-progress subcases (entry 565)

Own explicit definitions, explicitly non-progress; the posed
Conforti–Cornuéjols conjecture (catalogue known: verified up
to 10 ground elements, Abdi–Schwarcz v2) is untouched.  No
max-flow/min-cut (Mengerian) property, blocking-clutter
theorem, or counterexample is given.

Proved: clutters as antichains (`not_ssubset_of_isClutter`);
hitting sets monotone (`hits_mono`) and the universe hits when
every member is nonempty (`hits_univ`); every member meets
every blocker member (`inter_nonempty_of_mem_of_blocker`, the
double-blocker shadow); every hitting set contains a blocker
member (`exists_blocker_subset`); the packing bound
`P.card ≤ T.card` for a packing `P` and hitting set `T`
(`packing_card_le_hits_card`, `ν ≤ τ`), its blocker form, and
its weighted form (`packing_card_le_sum_weight`); the
triangle-edge clutter is a clutter, is its own blocker
(`triangle_blocker_iff`, `decide +kernel` disclosed), has
packing card at most one and hitting sets of card at least two
(gap shadow `1 < 2`), with `{0,1}` hitting; the square-cycle
clutter has a two-member packing and a two-point hitting set;
`main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 11 hits, path/repo only (upstream statement
path, dossier/data/atlas mirrors, an own Musemath mention),
no `proofs/` path.  Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata.  No
bodies/code/diffs/handoffs read, nothing copied or used.
Musemath-only regardless.  Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all eleven printed theorems.
