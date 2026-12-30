# sync-test-subquadratic — subcases (entry 467, non-progress)

Stated problem (CS, Lean-check): can one test in less than
quadratic time whether an automaton can be reset (is
synchronizing)? The classical pair-automaton test is
`O(k n²)`; whether `o(n²)` is possible for fixed `k` is
the open core. The Lean file uses its own explicit
definitions and is not claimed as a proof of the posed
target; the subquadratic question is untouched.

Genuine attempt (double thinking time, usage 0% at dispatch,
resets 5 Jan 18:18 GMT): scout 8 sequential desk batches a-h
(graphs, words, automata, combinatorics, geometry,
algorithms, codes, learning; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs72.log). Batches a/b/h dealt 8 (done problems
skipped: max-minimal-dominating-sets, g-thomasse-charbit,
legendre-pair-115, unambiguous-cfg-equivalence,
extremal-square-free-four-letters, ufa-complement-exponential,
shear-relation-all-rationals, universal-gluing-smooth-words,
efx-existence-additive); c 6 candidates + two held_elsewhere
(cfg-multiplicity-equivalence, one-relation-monoid,
sync-rank-conjecture done, skipped); d 5 + held_elsewhere +
two unparseable JSONDecodeError deals; e/f two unparseable
deals each; g 6 + one unparseable + held_elsewhere
(7 unparseable deals total, no lease identifier saved,
disclosed). 40 scout releases ok=True. Chosen
sync-test-subquadratic explicit lease 1a540450, ID matched
character-for-character, othersWorking 0, points 65,
PLAN #3359203, result #3359270, working lease released
ok=True (41 total). Structural candidates analysed/released,
no claim: Erdős girth, Conforti–Cornuéjols, K6-minor-free
hom-distinguishing, Gasca–Maeztu 7, triangle removal,
co-context-free period growth, Kolakoski recurrent, indexed
word problem, Cardoso subset bound, Lehnert, explicit vertex
expanders, type-II [72,36,16] code, Dobbertin APN, juntas,
LPN, sparse halfspaces, ReLU width.

GitHub search (all of GitHub, exact ID/title, metadata only):
all-GitHub exact-ID 0 PRs/issues, exact-title 0,
repositories 0, upstream exact-ID 0; code search 10 hits,
path/repo only — upstream `statements/sync-test-subquadratic.lean`
and `data/cs_lean.json`, dossier/catalogue/atlas mirrors
elsewhere, no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs
read, nothing copied.

Search (side probes, synctest72_search.py, exact):
all binary automata n=2,3,4 (16, 729, 65536):
synchronizing 12, 549, 51520 (75.0%, 75.3%, 78.6%);
maximum shortest reset word 1, 4, 9 = Černý bound (n-1)²;
maximum pair-merging depth 1, 3, 6. Černý family n≤12:
pair-merging depth n(n-1)/2, reset (n-1)² — pair graph has
quadratic diameter there, which does not force a quadratic
test. Sensitivity: 635/729 automata at n=3 and 3561/4000
sampled at n=4 have a single-transition change flipping
synchronizability (2640/8748 and 20691/96000 changes flip),
so no small set of transitions can be ignored in general.
Random pair-BFS scaling n=50..400 quadratic as expected.
No subquadratic algorithm and no Ω(n²) lower bound found.

Proved Lean subcases, explicitly non-progress:
sync_iff_pairMerge (synchronizing iff every pair merges);
exists_reset_length_le (pair merges within B ⇒ reset word
length ≤ n·B); not_sync_of_pair_never_merges;
not_sync_of_bijective; sync_of_constant_letter;
sync_of_subsingleton; main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs72.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
[propext, Classical.choice, Quot.sound] for
sync_iff_pairMerge / exists_reset_length_le / main_subcase,
none for the two obstructions, [propext] for
sync_of_constant_letter; early proof-script errors only
(DecidableEq/Fintype instances), fixed with no statement
change, that run's sorryAx not claimed; lake by elan path.
No handoffs read/used.

Entry 467 QUEUED behind 466, no posting/card attempted;
nothing upstream. Next entry 468. Skip
sync-test-subquadratic as fresh attempt without a new
subquadratic algorithm or quadratic lower-bound method.
