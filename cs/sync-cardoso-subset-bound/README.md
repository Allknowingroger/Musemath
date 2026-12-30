# sync-cardoso-subset-bound — non-progress subcases (entry 489)

Own explicit definitions, explicitly non-progress; Cardoso's bound
for synchronizing a chosen subset of states of a synchronizing
automaton is untouched. No bound in terms of the number of states
and the subset size alone is proved.

A word acts on states by folding the transition function; the image
of a finset of states under a word is its image finset, and a word
synchronizes a set when the image has at most one state. Proved:
`act_append`; `img_card_le` (image never grows); `img_mono`;
`syncs_of_card_le_one`; `syncs_mono` (synchronizing a set
synchronizes every subset); `img_append`; `syncs_append`
(synchronization persists under appending letters);
`syncs_pair_iff` (a pair is synchronized exactly when the two
states merge); `img_card_lt_of_merge` (merging two distinct states
of a set strictly shrinks its image); `syncs_of_constant_letter`;
`not_syncs_of_injective`; `exists_syncs_length_le` (reduction-step
bound: if every set of at least two states admits a word of length
at most `L` strictly shrinking its image, then every set `S` is
synchronized by a word of length at most `(|S| - 1) * L`);
`main_subcase`.

Side probes (not formalised, cardoso94_search.py): exact
subset-synchronization lengths by reverse BFS on subsets. For the
Černý automata (`a : i ↦ i + 1 mod n`, `b : 0 ↦ 1`, else identity)
the maximum length over subsets of size `s`, for `n = 3..10`,
reaches `(n-1)^2` at `s = n` (e.g. `n = 10`:
`0, 45, 60, 67, 72, 74, 76, 78, 80, 81` for `s = 1..10`); the
naive candidate bound `(s-1)(n-1)` already fails for pairs.
Exhaustively over all `65536` binary automata on `4` states
(`51520` synchronizing), the maxima by subset size are
`0, 6, 8, 9`, exactly the Černý profile. Random synchronizing
automata fall far below the Černý profile (e.g. `n = 8`, binary,
400 samples: maxima `0, 9, 13, 16, 19, 20, 21, 21` against
Černý's `0, 28, 37, 42, 44, 46, 48, 49`; `n = 12`, binary,
100 samples: maximum `14`). A first Černý variant with the merging
letter in the wrong direction (`b : 1 ↦ 0`) gave reset length only
about `2n` and was discarded and replaced. No proof of Cardoso's
bound and no counterexample were found.

Scout disclosure: batches a–d dealt normally (graphs, words,
automata, combinatorics; statement lines only, lease IDs saved
immediately, all scout leases released ok=True); batch e
(geometry) dealt two structural candidates, then two unparseable
JSONDecodeError deals stopped dealing for the iteration (no lease
identifier saved for those, disclosed in leasescs94.log). After a
wait, one explicit-lease retry for the batch-c candidate
sync-cardoso-subset-bound succeeded; PLAN and result notes posted,
working lease released ok=True.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs94.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for twelve printed
theorems and [propext, Quot.sound] for act_append. Early runs
proof-script errors only (unused section variables, unknown
Finset.image_pair name, injOn argument direction, Syncs unfolding
for omega, deprecated push_neg, induction-hypothesis argument
form, length-bound arithmetic), fixed with no statement change,
those runs' sorryAx not claimed; lake by elan path. No
handoffs/reviews/proof/PR bodies read or used, nothing
inadvertently seen.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 PRs/issues, all-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 12 hits path/repo only
(upstream statement and reductions paths, data/cs_lean.json,
dossier/data/atlas mirrors, no proofs/ path). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
