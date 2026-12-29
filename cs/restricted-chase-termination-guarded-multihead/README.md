# restricted-chase-termination-guarded-multihead — subcases (entry 459, non-progress)

Stated problem (CS, Lean-check): is all-instances restricted
chase termination decidable for guarded (multi-head) existential
rules?  The Lean file uses its own explicit definitions (`Rule`,
`Satisfied`, `Applicable`, `Step`, `chainRule`, `chainInstance`)
and is not claimed as a proof of the posed target; decidability
is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0%
at dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk
batches a–h (trees, matrices, hashing, languages, verification,
compilers, streaming, robotics; Lean-check), statement lines only
via allowlist extraction, lease IDs saved immediately
(leasescs64.log).  Batches a/b/c/f/g/h stopped after two
`nothing_matches` errors each; d dealt 4 then two `held_elsewhere`;
e dealt 6 usable candidates (one `held_elsewhere`, then
`too_many_leases`).  All 9 non-chosen scout leases released
ok=True.  Structural candidates analysed and released with no
claim (deterministic separability of timed languages, Lehnert's
conjecture, intensional vs extensional UCQ lineages, Seese's
conjecture).  Chosen restricted-chase-termination-guarded-multihead
on its dealt lease 18f9fab1, ID matched character-for-character,
othersWorking 0, points 65, PLAN #3356893, result #3357024,
working lease released ok=True (10 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): upstream exact-ID 0 PRs/issues,
all-GitHub exact-ID 0, exact-title 0, repositories 0; code search
exact ID 9 hits, path/repo metadata only — upstream
data/cs_lean.json and catalogue/dossier/atlas mirrors elsewhere,
no proofs/ path.  Verdict: non-duplicate, not crowded by exact
search, no proof on main by path metadata; Musemath-only
regardless.  No bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, `chase64_search.py`, restricted chase
simulation over binary predicates R/S, guarded bodies, one
existential, multi-head): single rules with head size ≤ 2
enumerated (220 rules): 170 terminate, 50 still applying after
40 steps (e.g. the chain and back-edge rules); the weakly-acyclic
subset (30 rules) all terminated, non-weakly-acyclic split
140 terminate / 50 not.  Random 2–3 rule sets: 247/500 terminate
within 40 steps.  A first larger enumeration (head ≤ 3, 200
steps) timed out at 280 s with no output and was replaced by the
bounded version above, disclosed.  No decidability route or
undecidability encoding found.

Proved Lean subcases, explicitly non-progress:
satisfied_mono (head satisfaction monotone in the instance);
not_applicable_of_satisfied; step_mono (chase steps only add
facts); not_applicable_after_step (a trigger is never
re-applicable after its own step); no_infinite_bounded /
no_infinite_inside (strictly increasing chase inside a bounded
instance cannot be infinite — bounded-domain termination);
guarded_triggers_finite; chain_applicable / chain_strict (chain
rule applicable at every finite stage); main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs64.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
exactly [propext, Classical.choice, Quot.sound] for all ten
printed theorems; early proof-script errors only (rewrite
orientation, unused-variable and seq-focus linter warnings),
sorryAx not claimed; lake by elan path.  No handoffs/reviews/
proof/PR bodies read or used, nothing inadvertently seen.

Entry 459 QUEUED behind 458, no posting/card attempted; nothing
upstream.  Next entry 460.  Skip
restricted-chase-termination-guarded-multihead as fresh attempt
without a new decidability/undecidability method.
