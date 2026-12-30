# e-pseudosegment-cutting — non-progress subcases (entry 570)

Own explicit definitions, explicitly non-progress; the posed
question — cutting `n` circles into pseudosegments (arcs, any two
of which meet at most once), catalogue known `Ω(n^{4/3})` cuts are
sometimes needed and `O(n^{13/9+ε})` always suffice — is
untouched. No improved upper bound and no hard family is proved.

Proved: pieces from cuts (`piecesOfCuts`, `piecesOfCuts_zero`,
`piecesOfCuts_pos`, `piecesOfCuts_of_pos`, `piecesOfCuts_le`); two
points in different pieces force at least two pieces
(`two_le_card_of_separated`); pair and incidence counts
(`two_mul_choose_two`, `total_incidences`, `total_points`); at
most one circle can stay nearly uncut under the pairwise
separation condition (`card_le_one_of_pairwise`), giving the
linear lower bound `2n - 1` total pieces (`total_pieces_ge`, far
below `n^{4/3}`); capacity shadow (`two_le_pieces_of_capacity`);
cutting at every intersection point gives at most `2n(n-1) ≤ 2n²`
pieces (`total_pieces_le_of_cut_all`, `quadratic_bound`);
piece-pair counting shadow (`le_pieces_of_pair_count`); exponent
arithmetic `4/3 < 13/9`, gap `1/9` (`exponent_gap`,
`scale_window`); total pieces at most total cuts plus `n`
(`total_pieces_le_cuts_add`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 10 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata. No bodies/code/diffs/handoffs read, nothing copied
or used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the eighteen printed
theorems.
