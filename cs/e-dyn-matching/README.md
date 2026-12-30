# e-dyn-matching — non-progress subcases (entry 543)

Own explicit definitions, explicitly non-progress; whether a
fully dynamic `(1 - ε)`-approximate matching can be
maintained with polylogarithmic update time is untouched.
No dynamic algorithm and no update-time lower bound is
given. Catalogue known: `(2 - √2) ≈ 0.585` and `1/2 + η`
approximations in polylogarithmic update time, and
`(1 - ε)` with update time `m^{0.5 - Ω(1)}` or
`n / 2^{Ω(√log n)}`.

Proved, for a bipartite matching `M : Finset (α × β)`
(pairwise disjoint endpoints) inside an edge set `E`: the
empty matching, singletons and subsets are matchings
(`matching_empty`, `matching_singleton`,
`matching_subset`); a matching has at most as many edges as
left or right vertices (`card_le_left`, `card_le_right`);
an edge with both endpoints free can be added, the greedy
repair step after an update (`matching_insert`), changing
the size by exactly one (`card_insert_of_free`,
`card_erase_of_mem`); a maximal matching meets every edge
in an endpoint (`maximal_of_forall`) and hence has at
least half the size of any other matching in the same edge
set, the static `1/2` bound dynamic algorithms must beat
(`card_le_two_mul_of_maximal`); and the catalogue constants
satisfy `1/2 < 2 - √2 < 3/5 < 1`
(`constants_window`), with `1 - ε > 2 - √2` whenever
`ε < √2 - 1` (`one_sub_gt_of_lt`). `main_subcase` combines
the half bound with the constant window.

Side probes (not formalised, dyn148_search.py): greedy
maximal-matching repair under random bipartite edge
insertions/deletions, 10 trials of 300 updates each — mean
ratio to optimum 0.896/0.885/0.841 and minimum ratio
0.786/0.761/0.757 at `n = 30/50/80`, mean repair scans
14.1/21.5/38.8 with maxima 62/69/121, so naive maximal
maintenance stays well below `(1 - ε)` for small `ε` on
these instances while its repair cost already grows with
`n`. No polylogarithmic-update `(1 - ε)` algorithm and no
lower bound found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title describes the
formal statement as omitting dynamic algorithms, graphs
and update times — title only seen, disclosed, no body
read, nothing used; all-GitHub exact-ID 0, exact-title 0
(first title query invalid syntax, rerun simplified),
repositories 0 exact (7 non-matching counted only); code
10 hits path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path.
Review-crowded at exact-ID level, no proof on main by path
metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read, nothing copied. Nothing upstream.
