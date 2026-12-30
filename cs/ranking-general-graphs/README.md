# ranking-general-graphs — non-progress subcases (entry 522)

Own explicit definitions, explicitly non-progress; the competitive
ratio of the Ranking algorithm for online bipartite matching
(catalogue known: between 0.635 and 0.72355, upper claimed
Dec 2026; 0.727 refereed) is untouched. No improved ratio bound
and no worse instance family is formalised.

Proved: matching cardinality bounds (`matching_card_le_left`,
`matching_card_le_univ_left`, `matching_card_le_univ_right`);
subsets, empty and singleton matchings (`matching_subset`,
`matching_empty`, `matching_singleton`); the greedy/Ranking
extension step (`matching_insert`); the maximal-matching half
bound — if every edge of `N` shares an endpoint with some edge of
`M` then `|N| ≤ 2|M|` (`card_le_two_mul_of_maximal`); the number
of rankings of `n` offline vertices is `n !` (`card_rankings`);
online matched-set growth by at most one per arrival
(`card_le_of_step_le`) and monotonicity
(`card_mono_of_subset_step`); catalogue-constant arithmetic
(`constants_gap`, `constants_lt_one`, `half_lt_lower`).
`main_subcase` combines these.

Side probes (not formalised, ranking127_search.py): exact expected
Ranking matching size over all permutations — complete bipartite
K_{n,n} ratio 1; nested neighbourhoods ratio
0.75/0.722/0.698/0.685/0.676/0.670/0.665 at n = 2..8, Monte Carlo
0.647/0.638/0.634 at n = 20/50/100, approaching the 1 - 1/e
scale; path ratio 0.834/0.875 at n = 6/8; greedy worst case on
nested n = 8 is 4. No improved ratio bound and no worse instance
family found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
1 open review issue whose title discusses the stated ratio window
(title only seen, disclosed, no body read, nothing used);
all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(3 non-matching counted only); code 10 hits path/repo only
(dossier/data/atlas mirrors and own Musemath mention), no
`proofs/` path. Review-crowded at exact-ID level, no proof on
main by path metadata; Musemath-only regardless. Nothing upstream.
