# sync-merge-given-state-linear — non-progress subcases (entry 542)

Own explicit definitions, explicitly non-progress; whether a
given state of an `n`-state synchronizing automaton can
always be merged with another state by a word of linear
length is untouched. No linear-length merging word and no
superlinear lower-bound family is given. Catalogue known:
upper bound `n^2/4 + O(n^(5/3))`, and the constant must be
at least `4/3`.

Proved, for an abstract deterministic automaton
`δ : Q → A → Q` with `run` extending `δ` to words and
`Merges δ w s t` meaning `w` sends `s` and `t` to the same
state: runs compose over concatenation (`run_append`, with
`run_nil`/`run_cons`/`run_singleton`); merging is reflexive
and symmetric (`merges_refl`, `merges_symm`), persists under
extension of the word (`merges_append`), and the empty word
merges exactly equal states (`merges_nil_iff`); the image of
the state set under a word has size at most `n`
(`card_image_le`) and shrinks monotonically under extension
(`card_image_append_le`); an image smaller than the state
set forces some distinct pair to merge
(`exists_pair_merged_of_card_image_lt`); a word merging
every pair has image of size at most one
(`card_image_le_one_of_merges_all`) and conversely
(`merges_all_of_card_image_le_one`); ordered off-diagonal
state pairs number at most `n^2` (`card_offdiag_le`); a
shortest merging word exists whenever some merging word does
(`exists_minimal_merges`) and none of its proper prefixes
merges (`prefix_not_merges_of_minimal`); the scaled
catalogue window `16n < 3n^2`, that is `4n/3 < n^2/4`, holds
for `n ≥ 6` (`constants_window`). `main_subcase` combines
extension persistence with the image bounds.

Side probes (not formalised, merge147_search.py): exact BFS
shortest merging words on random two-letter automata, 60
trials each — worst given-state merge length 4 at
`n = 10, 20, 40, 80` (0.400n down to 0.050n), worst pair
merge 8/10/9/10, unmergeable given states 2/600, 1/1200,
0/2400, 0/4800; a Cerny-like cycle-plus-collapse automaton
has worst given-state merge `n - 1` (9/19/39 at
`n = 10, 20, 40`) against worst pair merge `n(n-1)/2`
(45/190/780), so the given-state version is far easier on
these families. No linear-length proof and no superlinear
family found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims the problem
already refuted — title only seen, disclosed, no body read,
nothing used; all-GitHub exact-ID 0, exact-title 0,
repositories 0; code 10 hits path/repo only (dossier/data/
atlas mirrors, own Musemath mention), no `proofs/` path.
Review-crowded at exact-ID level, no proof on main by path
metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read, nothing copied. Nothing upstream.
