# g-condorcet-dimension-4-or-5 — non-progress subcases (entry 553)

Own explicit definitions, explicitly non-progress; the posed
question — maximum Condorcet dimension 4 or 5, catalogue lower
bound 4, upper bound 5 — is untouched. No embedding
construction in dimension 4, and no tournament shown to need
dimension 5, is given.

Proved: a tournament relation is irreflexive, total on
distinct alternatives and antisymmetric
(`tournament_irrefl`, `tournament_total`,
`tournament_antisymm`); a transitive tournament on a nonempty
finite set has a Condorcet winner, by maximum outdegree
(`exists_winner_of_transitive`), while the explicit 3-cycle is
a tournament with no Condorcet winner (`cycle3_tournament`,
`cycle3_no_winner`); pairwise votes for the two directions sum
to the voter count (`votes_add`), so majority over an odd
number of strict rankings is a tournament
(`majority_tournament`); unanimous pairwise preference is
majority preference (`majority_of_unanimous`) and an
alternative ranked first by every voter is the majority
Condorcet winner (`winner_of_top`); squared distance is zero
on the diagonal, nonnegative and symmetric (`sqDist_self`,
`sqDist_nonneg`, `sqDist_comm`), appending a zero coordinate
preserves squared distance (`sqDist_embed`) and hence spatial
preference (`prefers_embed`, the dimension-monotonicity
shadow), and spatial preference is irreflexive and asymmetric
(`prefers_irrefl`, `prefers_asymm`); on the line, moving an
alternative towards the voter never makes it farther
(`line_closer_right`, `line_closer_left`); there are
`2 ^ (n * n)` Boolean relations on `n` alternatives
(`card_relations`); `constants_window`; `main_subcase`.

GitHub all-search exact ID/title metadata only:
variant-crowded at variant level — upstream exact-ID 0 exact
(20 non-matching tokenised results counted only), all-GitHub
exact-ID 0, exact-title 0, repositories 0, code 11 hits
path/repo only including variant proof path
`proofs/g-condorcet-dimension-4-or-5.R1.H2.lean` and a
statement path on upstream main, plus dossier/data/atlas
mirrors; no exact-ID proof path. No bodies/code/diffs/
handoffs read, nothing copied. Musemath-only regardless.
Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms none for the three tournament basics, [propext] for
`cycle3_tournament`, [propext, Quot.sound] for
`cycle3_no_winner`, exactly
[propext, Classical.choice, Quot.sound] for the other
seventeen printed theorems.
