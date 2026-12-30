# bounded-cfl-inherent-ambiguity-decidable — subcases (entry 468, non-progress)

Stated problem (CS, Lean-check): given a context-free
grammar promised to generate a bounded language (contained
in `w₁*⋯wₖ*`), is it decidable whether the language is
inherently ambiguous? Inherent ambiguity is undecidable for
general CFLs; the bounded case is the open core. The Lean
file uses its own explicit definitions, does not formalise
context-free grammars, and is not claimed as a proof of the
posed target; decidability is untouched.

Genuine attempt (double thinking time, usage 0% at dispatch,
resets 5 Jan 18:18 GMT): scout 8 sequential desk batches a-h
(trees, matrices, graphs, words, automata, combinatorics,
geometry, algorithms; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs73.log). Batches a/b two nothing_matches each, no
lease; c graphs 7 candidates + held_elsewhere (done problems
skipped: legendre-pair-115, g-thomasse-charbit,
max-minimal-dominating-sets); d words 8 (done skipped:
extremal-square-free-four-letters, one-relation-monoid,
shuffle-squares-4-avoidable, sync-aperiodic-strong-n-1,
sync-rank-conjecture); e automata 8 (done skipped:
shear-relation-all-rationals, kolakoski-complement,
sync-aperiodic-strong-n-1); f combinatorics 5 + two
unparseable JSONDecodeError deals; g/h two unparseable deals
each (6 unparseable deals total, no lease identifier saved,
disclosed; probe confirmed HTTP 503, 17 bytes, no lease).
28 scout releases ok=True, othersWorking 0. Structural
candidates analysed/released, no claim: explicit vertex
expanders, K6-minor-free hom-distinguishing closure,
Conforti–Cornuéjols, triangle removal, PAC learning DFA,
Kolakoski recurrent, Cardoso subset bound, Lehnert,
deterministic separability of timed languages, Gasca–Maeztu
7, Erdős girth. Chosen bounded-cfl-inherent-ambiguity-decidable
from scout batches d/e; explicit lease attempts during the
desk 503 outage returned unparseable responses with no lease
identifier saved, disclosed; see POSTING-cs73.md for the
final lease/note state.

GitHub search (all of GitHub, exact ID/title, metadata only):
all-GitHub exact-ID 0 PRs/issues, exact-title 0,
repositories 0; upstream-scoped tokenised search returned 4
unrelated open review-issue titles (titles seen, disclosed,
no bodies read); code search 9 hits, path/repo only —
upstream `data/cs_lean.json`, dossier/catalogue/atlas mirrors
elsewhere, no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs
read, nothing copied.

Search (side probes, boundedcfl73_search.py, exact):
classical inherently ambiguous bounded language
{a^i b^j c^k : i=j or j=k} has 61 words of length 60,
exactly one (a^20 b^20 c^20) ambiguous under the natural
union grammar — ambiguity is sparse there, so finite-length
censuses do not obviously decide inherent ambiguity.
Exponent-tuple collisions for random blocks were common once
blocks share letters (e.g. blocks bb/a/a: 49 words of length
≤12, 42 colliding, max 13 preimages), so bounded
presentations are far from unique. Random small grammars
(400, three nonterminals, binary alphabet, CYK parse
counting to length 8): 184 ambiguous within the bound
(first ambiguous length ≤5 in 165), 216 with no ambiguity
up to length 8, which settles nothing. No decidability
route and no undecidability encoding found.

Proved Lean subcases, explicitly non-progress:
expand_length; bounded_count_le (k nonempty blocks ⇒ at
most (n+1)^k words of length n, polynomial growth);
bounded_empty/singleton/subset/blockStar; ambiguous_iff;
not_inherentlyAmbiguous_unrestricted (unrestricted parse
types ⇒ no language inherently ambiguous, so a finiteness
restriction is essential);
inherentlyAmbiguousFinite_iff_infinite (finite parse types
⇒ inherent ambiguity exactly for infinite languages);
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs73.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
[propext, Classical.choice, Quot.sound] for expand_length /
bounded_count_le / ambiguous_iff /
inherentlyAmbiguousFinite_iff_infinite / main_subcase,
[propext, Quot.sound] for bounded_singleton /
not_inherentlyAmbiguous_unrestricted, none for
bounded_subset; early proof-script errors only (flatten
name, universe levels, single_le_sum form), fixed with no
statement change, those runs' sorryAx not claimed; lake by
elan path. No handoffs read/used.

Entry 468 QUEUED behind 467, no posting/card attempted;
nothing upstream. Next entry 469. Skip
bounded-cfl-inherent-ambiguity-decidable as fresh attempt
without a new decidability algorithm or undecidability
encoding for bounded CFLs.
