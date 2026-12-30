# sync-eulerian-half-square — non-progress subcases (entry 545)

Own explicit definitions, explicitly non-progress; whether
every synchronizing Eulerian automaton on `n` states has a
reset word of length at most `(n^2 - 3) / 2` is untouched.
No reset-word upper bound and no lower-bound family is
given. Catalogue known: `n^2 - n log2 n + O(n)` proved, and
a 4-letter family reaches `floor ((n^2 - 3) / 2)`.

Proved, for a deterministic automaton `δ : V → A → V` with
runs over words, reset words (all states end together), and
the Eulerian condition that every state has indegree equal
to the alphabet size (its outdegree): runs compose over
concatenation (`run_append`); a reset word stays reset
under extension (`resets_append`); the empty word resets
only a subsingleton (`resets_nil_iff`, `not_resets_nil`); a
word all of whose letters act injectively never merges two
states, so an automaton of permutation letters on at least
two states has no reset word
(`run_injective_of_forall_injective`,
`not_resets_of_forall_injective`); a reset word whose
prefix does not reset ends in a non-injective letter, the
shortest-reset-word shadow (`last_letter_not_injective`);
indegrees sum to `n * |A|` (`sum_indeg`), so some state has
indegree at least `|A|` and some at most `|A|`
(`exists_indeg_ge`, `exists_indeg_le`); every state of an
Eulerian automaton over a nonempty alphabet has a
predecessor (`exists_pred_of_eulerian`); a letter whose
fibres have size at most `k` satisfies `n ≤ k * |image|`
(`card_le_mul_card_image`); and the bound arithmetic
`2 * ((n^2 - 3) / 2) ≤ n^2 - 3` and `(n^2 - 3) / 2 < n^2 - n`
for `n ≥ 3` (`bound_arith`). `main_subcase` combines the
predecessor with the Eulerian indegree.

Side probes (not formalised, euler150_search.py): random
Eulerian automata (two letters, indegree = outdegree = 2,
strongly connected) were synchronizing in most trials, with
mean shortest reset length 5.79/7.91/8.84/10.45/11.39 and
maxima 11/15/19/21/23 at `n = 6/8/10/12/14`, far below
`(n^2 - 3) / 2`. Hill-climbing by in-stub swaps preserving
the Eulerian property reached reset lengths 12/18/45 at
`n = 6/8/10` against bounds 16/30/48. No upper-bound proof
and no extremal family found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims the
conjecture was already refuted — title only seen, disclosed,
no body read, nothing used; all-GitHub exact-ID 0,
exact-title 0, repositories 0; code 11 hits path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path. Review-crowded at exact-ID level, no proof
on main by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied, no rate
limit hit. Nothing upstream.
