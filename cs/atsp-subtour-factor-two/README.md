# atsp-subtour-factor-two — subcases (entry 458, non-progress)

Stated problem (CS, Lean-check): is the asymmetric TSP subtour LP
always within a factor 2 of the optimal tour (metric costs)?
The Lean file uses its own explicit definitions (`Feasible`,
`cost`, `indicator`, `IsTour`) and is not claimed as a proof of
the posed target; the factor-2 question is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (networks, data, security, parallel, streaming, online,
robotics, vision; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs63.log).
Batches a/c/e/g/h stopped after two `nothing_matches` errors each;
b dealt 5 then two `held_elsewhere`; d dealt 3 with `held_elsewhere`
errors ending the batch; f dealt 1 (this problem) then two
`held_elsewhere`.  All 9 non-chosen scout leases released ok=True.
Structural candidates analysed and released with no claim
(Knyazev–Argentati sine bound, subquadratic edit distance, smallest
grammar, sum-of-pairs MSA, triangle detection, set-agreement
registers, CCV/DFS in NC).  Chosen atsp-subtour-factor-two on
explicit lease 5c8629f6, ID matched character-for-character,
othersWorking 1, points 107, PLAN #3356726, result #3356819,
working lease released ok=True (10 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): upstream exact-ID 0 PRs/issues,
all-GitHub exact-ID 0, exact-title 0, repositories 0; code search
exact ID 13 hits, path/repo metadata only — upstream
reductions/atsp-subtour-factor-two.R1.lean and .R1.H2.R1.lean,
proofs/atsp-subtour-factor-two.R1.H2.R1.H1.lean, data/cs_lean.json
and catalogue/dossier/atlas mirrors elsewhere.  Verdict: no
exact-ID PR, but a variant proof path exists on upstream main, so
crowded/duplicate at variant level; Musemath-only regardless.  No
bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, `atsp63_search.py`, exact subtour LP via
HiGHS over all subsets plus brute-force tour, metric closure of
random/discrete base costs): random metric best tour/LP ratios
n=3..8 were 1.0, 1.053, 1.132, 1.099, 1.056, 1.082; discrete-cost
families n=5..8 best ≤1.08; circle/cluster/layered families ratio
1.0; hill-climbing base costs reached 1.125 (n=6) and 1.143
(n=7).  No instance with ratio above 2 and nothing near 2 at
these sizes; the known near-2 family is large.  No better upper
bound found.

Proved Lean subcases, explicitly non-progress:
tour_indicator_feasible (a tour's indicator is subtour-feasible);
cost_indicator (its cost is the tour cost, so LP optimum ≤ tour);
feasible_cost_ge (off-diagonal costs ≥ m force feasible cost
≥ n·m); cost_smul; three_cost_eq (n=3 feasible points are convex
combinations of the two directed 3-cycles); three_min_le_cost
(n=3 integrality ratio 1); main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs63.txt), no
sorry/admit/native_decide, no linter warnings final, axioms exactly
[propext, Classical.choice, Quot.sound] for all seven printed
theorems; early proof-script errors only (indicator nonnegativity
simp, in-flow injectivity form, cost_indicator simp orientation,
n=3 missing in-flow equation), sorryAx not claimed; lake by elan
path.  No handoffs/reviews/proof/PR bodies read or used, nothing
inadvertently seen.

Entry 458 QUEUED behind 457, no posting/card attempted; nothing
upstream.  Next entry 459.  Skip atsp-subtour-factor-two as fresh
attempt without a large near-2 instance construction or a new
upper-bound method.
