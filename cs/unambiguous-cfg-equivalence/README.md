# unambiguous-cfg-equivalence — subcases (entry 464, non-progress)

Stated problem (CS, Lean-check): is equivalence of unambiguous
context-free grammars decidable? The Lean file uses its own explicit
definitions (a grammar modelled by its derivation-count function) and
is not claimed as a proof of the posed target; decidability is
untouched.

Genuine attempt (double thinking time, usage 0% at dispatch, resets
5 Jan 18:18 GMT): scout 8 sequential desk batches a-h (graphs, words,
automata, combinatorics, geometry, algorithms, codes, learning;
Lean-check), statement lines only via allowlist extraction, lease IDs
saved immediately (leasescs69.log). Batch a one unparseable
JSONDecodeError deal (no lease identifier saved, disclosed) and three
held_elsewhere; b ended on two too_many_leases, c/d/e/f/g/h initially
too_many_leases until non-chosen leases were released batch by batch,
then dealt normally (done problems skipped). 36 scout releases
ok=True. Chosen unambiguous-cfg-equivalence kept on dealt lease
baf37287, ID matched character-for-character, othersWorking 0,
points 107, PLAN #3358421, result note and working-lease release
recorded in POSTING-cs69.md. Structural candidates analysed/released,
no claim: K6-minor-free homomorphism-distinguishing closure, triangle
removal, Erdős girth, SL(3,Z) subgroup membership, Cardoso subset
bound, polycube unfolding, quantitative Steinitz, polygonizations,
3-manifold homeomorphism in NP, edit distance, secret sharing, key
agreement, LDCs, LPN.

GitHub search (all of GitHub, exact ID/title, metadata only):
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 9 hits, path/repo only — upstream data/cs_lean.json,
dossier/catalogue/atlas mirrors elsewhere, no proofs/ path.
Disclosure: the upstream-scoped tokenised query returned 10 unrelated
review-issue titles (titles seen, no bodies read). Verdict:
non-duplicate, not crowded by exact search, no proof on main by path
metadata; Musemath-only regardless. No bodies/code/diffs/handoffs
read, nothing copied.

Search (side probes, ucfg69_search.py, exact derivation counting for
random CNF grammars, 3 nonterminals, words length <=7): 3000 trials,
2856 nonempty, 448 unambiguous nonempty within bound, 2408 ambiguous,
maximum count 177911; 123380 same-support-up-to-length-6 pairs, none
both-unambiguous differing at length 7 in this sample. No decidability
route and no undecidability encoding found.

Proved Lean subcases, explicitly non-progress: langEquiv_refl/symm/
trans; countEquiv_langEquiv; unamb_of_countEquiv;
countEquiv_iff_langEquiv_of_unamb (under the promise on both sides,
language equivalence iff count equivalence); decidable_agree_mem
(finite-list agreement decidable); langEquiv_of_agree_of_subset;
langEquiv_of_subset_subset; unamb_allOnce; unamb_uptoOnce;
bounded_agree_not_equiv (for every k, two unambiguous grammars agree
on all words of length <= k but are not equivalent);
unamb_nonemptyOnce; not_unamb_lenCount; langEquiv_not_countEquiv
(equal languages, unequal counts without the promise); main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs69.txt), no
sorry/admit/native_decide, no linter warnings final, axioms none for
langEquiv_refl/unamb_allOnce, [propext] for unamb_uptoOnce,
[propext, Quot.sound] for countEquiv_langEquiv/
langEquiv_of_subset_subset, [propext, Classical.choice, Quot.sound]
for the rest printed; early runs proof-script errors only
(unfold/split form, iff/arrow precedence), fixed with no statement
change, those runs' sorryAx not claimed; lake by elan path. No
handoffs read/used.

Entry 464 QUEUED behind 463, no posting/card attempted; nothing
upstream. Next entry 465. Skip unambiguous-cfg-equivalence as fresh
attempt without a new decidability or undecidability method.
