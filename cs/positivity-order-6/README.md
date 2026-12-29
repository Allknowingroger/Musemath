# positivity-order-6 — subcases (entry 454, non-progress)

Stated problem (CS, Lean-check): is Positivity decidable for integer
linear recurrences of order 6 — given integer coefficients and initial
terms, decide whether every term is nonnegative?  The Lean file uses
its own explicit definitions (`Rec`, `Positive`) and is not claimed as
a proof of the posed target; decidability at order 6 is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (distributed, quantum, logic, verification, streaming, online,
robotics, vision; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs59.log).  Batches
e/g/h stopped after two nothing_matches errors each, batch f after two
held_elsewhere; all 23 non-chosen scout leases released ok=True.
Structural candidates analysed and released with no claim (MPC
one-vs-two cycles, VOLUME gap, LOCAL colouring, CONGEST SSSP, perfect
matching in NC, NP outside BQP, PPT-squared dimension 4, minimal
K-degree, bounded arithmetic, VASS, LTL-in-CTL, EPPA tournaments,
Seese, Asser spectrum, ATSP subtour; done srs-aaa-babb and
two-rule-termination skipped).  Chosen positivity-order-6 by explicit
lease ed4c5741, ID matched character-for-character, othersWorking 0,
points 107, PLAN #3355685, result #3355716, working lease released
ok=True (24 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): all-GitHub exact-ID 0 PRs/issues,
exact-title 0, repositories 0; code search exact ID 9 hits,
path/repo metadata only — a dossier mirror, upstream data/cs_lean.json
and catalogue/atlas mirrors elsewhere, no upstream proofs/ path.
The upstream-scoped tokenised search returned 4 unrelated open/closed
review issues about other problems' positivity (titles seen,
disclosed; no bodies read).  Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata; Musemath-only
regardless.  No bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, not formalised except the subcases below;
`pos59_search.py`): exhaustive ternary coefficients (c5 ≠ 0) with
three initial patterns, 1,458 instances to 300 terms — 1,094 have a
negative term, latest first negative at n = 88.  Random coefficients
in [-3,3], initials in [0,5], 20,000 instances to 500 terms — 3,901
with no negative term, 9 first negative at n ≥ 100, latest n = 221
(coefficients (0,0,1,0,3,-1), initials (3,2,4,3,3,3)), so finite
checks to a few hundred terms do not settle positivity even for tiny
coefficients.  Near-boundary dominant-root sampling (40,000 draws):
83 with second/dominant modulus ratio > 0.98 and positive real
dominant root, several with no negative term in 2,000 terms.  No
decidability route and no hard-instance family found.

Proved Lean subcases, explicitly non-progress
(`PositivitySubcases.lean`):
* `positive_of_nonneg`, `pos_of_pos`: nonnegative (resp. positive)
  coefficients and initial terms give positivity;
* `rec_add`, `positive_smul`, `rec_shift`, `positive_shift`: closure
  under sums, nonnegative scalars and shifts;
* `geometric`, `geometric_positive`, `not_positive_of_neg_ratio`:
  order-one recurrences are geometric, with a positivity criterion;
* `positive_of_eventually_periodic`: eventually periodic sequences
  reduce to a finite check on preperiod plus one period;
* finite-horizon positivity is decidable (instance);
* `positive_tail_of_dominates`, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs59.txt), no sorry/admit/native_decide, no linter
warnings in the final run.  Axioms: [propext, Classical.choice,
Quot.sound] for positive_of_nonneg/pos_of_pos/positive_smul/
geometric_positive/not_positive_of_neg_ratio/
positive_tail_of_dominates/main_subcase, [propext] for
rec_add/geometric, [propext, Quot.sound] for
rec_shift/positive_of_eventually_periodic, none for positive_shift.
Early runs had proof-script errors only (positivity tactic,
simp/omega forms), fixed with no statement change; those runs'
sorryAx is not claimed.  `lake` was invoked by its elan path.

Exact-ID GitHub verdict as above, othersWorking 0 at lease,
independently written.  No handoffs/reviews/proof bodies were read or
used.  Nothing submitted upstream (no fork); Musemath entry 454
QUEUED behind 453.  Skip positivity-order-6 as a fresh attempt
without a new decidability method (dominant-root separation /
certificate synthesis) or hard-instance construction.
