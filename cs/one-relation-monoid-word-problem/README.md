# one-relation-monoid-word-problem — subcases (entry 461, non-progress)

Stated problem (CS, Lean-check): for words `u, v` over a finite
alphabet, is the word problem of the one-relation monoid
`⟨A | u = v⟩` decidable for every fixed pair `(u, v)`?  The Lean
file uses its own explicit definitions (`Step`, `Eqv`, `DStep`)
and is not claimed as a proof of the posed target; decidability
is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0%
at dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk
batches a–h (sorting, matrices, graphs, words, automata,
combinatorics, geometry, algorithms; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs66.log).  a/b two `nothing_matches` each; c 6 deals with
two `held_elsewhere`; d 8 deals; e 5 deals, one `held_elsewhere`,
then two unparseable JSONDecodeError deals; f/g/h each stopped
after two unparseable deals (8 such deals total, no lease
identifier saved, disclosed; probe confirmed HTTP 503, 17 bytes).
All 19 non-chosen scout leases released ok=True.  Structural
candidates analysed and released with no claim (triangle removal,
Erdős girth, Legendre pair 115, Conforti–Cornuéjols, explicit
vertex expanders, Thomassé–Charbit, two-head two-way
nondeterminism, smooth-words complexity, shuffle squares,
UFA complement, extremal square-free, Kolakoski recurrent,
indexed word problem, universal gluing, surjective CA,
SL(3,ℤ) identity, MIX indexed).  Chosen
one-relation-monoid-word-problem by explicit lease 0b125617
after two unparseable explicit-lease attempts during the 503
outage (disclosed), ID matched character-for-character,
othersWorking 0, points 107, PLAN #3357580, result #3357582,
working lease released ok=True (20 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): all-GitHub exact-ID 0
PRs/issues, exact-title 0, repositories 0; code search exact ID
11 hits, path/repo metadata only — dossier/catalogue/atlas
mirrors and upstream data/cs_lean.json, no proofs/ or statements/
path.  Disclosure: the upstream-scoped query was tokenised by
search and returned 15 unrelated open/closed review-issue titles
(metadata only, seen, not used).  Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless.  No bodies/code/diffs/handoffs read,
nothing copied.

Search (side probes, `onrel66_search.py`, exact BFS): 35
length-preserving binary relations with `|u|,|v| ≤ 3` gave 2,397
equivalence classes on words of length ≤6, largest class 64
(`a = b`, all length-6 words).  Length-changing relations
`|u|,|v| ≤ 3`, endpoints ≤5, intermediates capped at 9: 2,559
equal pairs whose shortest path needs an intermediate up to 4
longer than both endpoints (e.g. `aaa = b`, `bbbba` to `abbbb`
in 8 steps via length 9).  Random ternary relations: reachable
sets within cap 10 of size 1–35.  `ab = ba` class of `aabbaa`
has 15 words, all with the same letter counts.  No decidability
route or undecidable presentation found.

Proved Lean subcases, explicitly non-progress:
step_symm; eqv_refl/symm/trans/of_step; eqv_u_v; step_context;
eqv_context (congruence in context); eqv_append;
length_eq_of_step/eqv (`|u| = |v|` preserves length);
count_eq_of_step/eqv (equal letter counts preserved);
length_le_of_dstep/star (directed `u → v`, `|v| ≤ |u|`, never
increases length); eq_of_step_self/eqv_self (relation `u = u`
identifies nothing); main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs66.txt), no
sorry/admit/native_decide, no linter warnings final, axioms none
for step_symm/eq_of_eqv_self, [propext] for eqv_context/
eqv_append/length_eq_of_eqv/count_eq_of_eqv/main_subcase,
[propext, Quot.sound] for length_le_of_dstep_star; early runs
unused-variable linter warnings only, fixed, no statement change;
lake by elan path.  No handoffs/reviews/proof/PR bodies read or
used, nothing inadvertently seen beyond the GitHub titles above.

Entry 461 QUEUED behind 460, no posting/card attempted; nothing
upstream.  Next entry 462.  Skip one-relation-monoid-word-problem
as fresh attempt without a decidability proof for all pairs or an
undecidable presentation method.
