# eppa-finite-tournaments — subcases (entry 457, non-progress)

Stated problem (CS, Lean-check): do finite tournaments have the
extension property for partial automorphisms (EPPA)?  The Lean file
uses its own explicit definitions (`IsTournament`, `IsAut`,
`IsPartialAut`, `HasEPPAWitness`) and is not claimed as a proof of
the posed target; EPPA for general finite tournaments is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (hashing, sorting, matrices, approximation, quantum, logic,
verification, streaming; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately (leasescs62.log).
Batches a/b/c/h stopped after two `nothing_matches` errors each;
d dealt 1 then two `held_elsewhere`; e dealt 2 then two
`held_elsewhere`; f dealt 8; g dealt 4 with `held_elsewhere` errors
ending the batch.  All 15 non-chosen scout leases released ok=True.
Structural candidates analysed and released with no claim
(ATSP subtour factor two, NP outside BQP, PPT-squared dim 4,
lambda-74-bits, bounded arithmetic hierarchy, restricted chase,
every-real-K-below-random, positivity general/order-6, minimal
K-degree, C-reducible vs K-reducible; done path-query and
one-rule-srs skipped).  Chosen eppa-finite-tournaments on explicit
lease 2dc40a0a, ID matched character-for-character, othersWorking 0,
points 107, PLAN #3356404, result #3356621, working lease released
ok=True (16 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): upstream exact-ID 0 PRs/issues,
all-GitHub exact-ID 0, exact-title 0, repositories 0; code search
exact ID 13 hits, path/repo metadata only — upstream
statements/eppa-finite-tournaments.lean,
reductions/eppa-finite-tournaments.R1.lean, data/cs_lean.json and
catalogue/dossier/atlas mirrors elsewhere, no proofs/ path.
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata; Musemath-only regardless.  No
bodies/code/diffs/handoffs read, nothing copied.  (First exact-title
query failed 422 invalid syntax from punctuation in the title;
retried without punctuation, disclosed.)

Search (side probes, `eppa62_search.py`, exact partial-automorphism
enumeration plus annealed witness search): directed 3-cycle all
22/22 partial automorphisms extend within itself; Paley tournament
on 5 vertices all 286/286 extend within itself (10 automorphisms),
so it is its own EPPA witness; Paley 7: 2,570/2,864 extend within
itself.  Transitive tournaments: partial automorphisms 20/70/252
for n = 3/4/5, annealed witnesses on up to 8 vertices reached only
16/20, 36/70, 72/252 extendable; regular 5-tournament 156/256;
random 6-vertex tournaments about 64–96 of ~660–694.  No general
witness construction and no counterexample found; annealing was
weak on transitive cases and is not evidence either way.

Proved Lean subcases, explicitly non-progress:
tournament_asymm/total; aut_id/comp/inv; partialAut_empty;
partialAut_singleton (every singleton map is a partial
automorphism); partialAut_restrict; partialAut_of_aut;
outdegree_eq_of_aut; eppa_vertex_transitive (an EPPA witness has an
automorphism sending any embedded vertex to any other);
hasEPPA_of_le_one; cycle3_tournament; cycle3_rotation_aut;
cycle3_reflection_not_aut; extend_rotation; hasEPPA_two (every
2-vertex tournament has the directed 3-cycle as EPPA witness);
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs62.txt), no
sorry/admit/native_decide, no linter warnings final, axioms exactly
[propext, Classical.choice, Quot.sound] for all seven printed
theorems; early proof-script errors only (subst variable,
addRight apply form, classical instance blocking decide, beta
reduction, a sed-truncated comment), sorryAx not claimed; lake by
elan path.  No handoffs/reviews/proof/PR bodies read or used,
nothing inadvertently seen.

Entry 457 QUEUED behind 456, no posting/card attempted; nothing
upstream.  Next entry 458.  Skip eppa-finite-tournaments as fresh
attempt without a new EPPA witness construction or counterexample
method for general finite tournaments.
