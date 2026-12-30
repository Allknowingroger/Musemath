# cfg-multiplicity-equivalence — subcases (entry 463, non-progress)

Stated problem (CS, Lean-check): do two context-free grammars give
every word the same number of derivations — decidability of
multiplicity equivalence. The Lean file uses its own explicit
definitions (a grammar modelled by its derivation-count function)
and is not claimed as a proof of the posed target; decidability is
untouched.

Genuine attempt (double thinking time, usage 0% at dispatch,
resets 5 Jan 18:18 GMT): scout 8 sequential desk batches a-h
(trees, matrices, hashing, languages, verification, compilers,
streaming, robotics; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs68.log). Batches a-g stopped after two consecutive
unparseable JSONDecodeError deals each (14 such deals, no lease
identifier saved, disclosed; probe confirmed HTTP 503, 17 bytes);
batch h two nothing_matches. After a wait, retry batches i (graphs)
and j (words) dealt normally: i dealt thomasse-charbit (done),
gasca-maeztu-7, explicit-vertex-expanders, conforti-cornuejols,
max-minimal-dominating-sets (done), legendre-pair-115 (done) with
two held_elsewhere; j dealt primitive-words-not-cf (done),
word-equations-in-np (done), cfg-multiplicity-equivalence,
universal-gluing-smooth-words (done), then two too_many_leases.
9 non-chosen scout leases released ok=True. Chosen
cfg-multiplicity-equivalence kept on dealt lease 2ccde258, ID
matched character-for-character, othersWorking 0, points 107,
PLAN #3358003, result note and working-lease release recorded in
POSTING-cs68.md.

GitHub search (all of GitHub, exact ID/title, metadata only):
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 12 hits, path/repo only — upstream
reductions/cfg-multiplicity-equivalence.R1.lean and
proofs/cfg-multiplicity-equivalence.R1.H1.lean (a variant proof
path on upstream main), data/cs_lean.json, dossier/catalogue/atlas
mirrors elsewhere. Disclosure: the upstream-scoped tokenised query
returned 5 unrelated review-issue titles (titles seen, no bodies
read). Verdict: no exact-ID PR, but crowded/duplicate at variant
level upstream; Musemath-only regardless. No bodies/code/diffs/
handoffs read, nothing copied.

Search (side probes, cfg68_search.py, exact derivation counting for
CNF grammars): S -> SS | a counts for a^n are Catalan
1,1,2,5,14,42,132,429 while S -> AS | a (A -> a) counts 1 — same
language a+, counts differ from n=3. Random CNF grammars (3
nonterminals, 3000 trials): 2252 nonempty on words of length <=6,
1582 ambiguous within that bound, maximum count 40475, 919
same-support-different-count collisions against earlier grammars,
654 distinct supports. A two-nonterminals-both-SS grammar counts
a^n as 1,2,8,40,224,1344,8448,54912,366080,2489344. No decidability
route and no undecidability encoding found; small-grammar data only
confirm multiplicity is strictly finer than language.

Proved Lean subcases, explicitly non-progress: equiv_refl/symm/
trans (multiplicity equivalence is an equivalence relation);
lang_eq_of_equiv; equiv_of_unambiguous_lang_eq (two unambiguous
grammars are multiplicity equivalent iff same language, forward
direction lang_eq_of_equiv); unambiguous_of_equiv;
decidable_forall_mem (finite-list agreement decidable);
equiv_of_forall_mem_of_subset; catalanRec_values (1,1,2,5,14);
catalanRec_pos; same_lang_examples (Catalan-count and count-one
grammars both have language a+); not_equiv_examples (aaa counts 2
vs 1); unambiguous_grammarUnamb; not_unambiguous_grammarAmb;
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs68.txt), no
sorry/admit/native_decide, no linter warnings final, axioms none
for equiv_refl/symm/trans and unambiguous_of_equiv, [propext] for
unambiguous_grammarUnamb, [propext, Quot.sound] for
lang_eq_of_equiv, [propext, Classical.choice, Quot.sound] for the
rest; early runs proof-script errors only (Set coercion form,
Catalan termination/getD lemma names, omega hypotheses), fixed with
no statement change, those runs' sorryAx not claimed; lake by elan
path. No handoffs read/used.

Entry 463 QUEUED behind 462, no posting/card attempted; nothing
upstream. Next entry 464. Skip cfg-multiplicity-equivalence as
fresh attempt without a new decidability or undecidability method.
