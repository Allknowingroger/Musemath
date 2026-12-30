# reset-word-in-nc — non-progress subcases (entry 500)

Own explicit definitions, explicitly non-progress; whether a reset
word can be found in NC is untouched. No parallel algorithm and no
lower bound is given.

Proved: `act_append`; `resets_append_right`, `resets_append_left`
(reset words persist under appending or prepending letters);
`resets_of_constant` (a constant letter resets in one step);
`not_resets_of_bijective` (no reset word when every letter acts
bijectively on at least two states); `image_card_le`, `image_mono`,
`image_append`, `image_card_lt_of_merge` (merging two distinct states
strictly shrinks the image); `exists_collapse_length_le` (quantitative
pair-merging criterion: pair-merging words of length at most `L` give
a word of length at most `(|S| - 1) * L` collapsing `S`);
`exists_resets_of_pair_merge`; `exists_shortest_resets`;
`main_subcase` (reset word of length at most `(n - 1) * L`).

Side probes (not formalised, reset105_search.py): shortest reset words
by subset BFS. Random binary automata synchronized in 233/300 to
291/300 of cases for `n = 4` to `12`, mean shortest lengths 2.85 to
7.72 against the Černý bound `(n-1)^2`, attained exactly by the Černý
automaton for `n = 3` to `12`. Exhaustively at `n = 4`, 51520 of 65536
binary automata synchronize, maximum shortest length 9. Greedy
subset-shrinking stalled on most synchronizing instances (succeeded
133/233 down to 39/286). Maximum pair-merging distances averaged
4.54, 5.38 and 5.88 at `n = 8, 12, 16`. No NC algorithm and no lower
bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 1
open review issue whose title contains the exact identifier and a
short sketch fragment (title seen, no body read, nothing used or
copied), all-GitHub exact-ID 0, exact-title 0, repositories 0, code
10 hits path/repo only, no `proofs/` path. Verdict: crowded at review
level upstream, no exact-ID proof path; Musemath-only regardless.
Nothing upstream.
