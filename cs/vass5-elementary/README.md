# vass5-elementary — subcases (entry 455, non-progress)

Stated problem (CS, Lean-check): five counters — is reachability
for vector addition systems of dimension 5 elementary?  The Lean
file uses its own explicit definitions (`Step`, `Reach`, `Reach1`)
and is not claimed as a proof of the posed target; the elementary
complexity question at dimension 5 is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (approximation, quantum, logic, security, parallel, online,
vision, databases; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs60.log).  Batches
a/b/f stopped after two held_elsewhere errors each, d/g/h after two
nothing_matches each; all 17 non-chosen scout leases released
ok=True.  Structural candidates analysed and released with no claim
(ATSP subtour factor two, PPT-squared dimension 4, NP outside BQP,
every real below a random, c-reducible implies K-reducible, CQA
primary-key dichotomy, bounded arithmetic hierarchy, CCV/perfect
matching in NC, set-agreement registers, CONGEST SSSP, LOCAL
colouring; done positivity-order-6 and path-query skipped).
Chosen vass5-elementary by explicit lease 54b37fd4, ID matched
character-for-character, othersWorking 0, points 65,
PLAN #3355877, result #3355985, working lease released ok=True
(18 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): all-GitHub exact-ID 0 PRs/issues,
exact-title 0, repositories 0; code search exact ID 8 hits,
path/repo metadata only — upstream data/cs_lean.json and
catalogue/atlas mirrors elsewhere, no proofs/ path.  Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless.  No bodies/code/diffs/
handoffs read, nothing copied.  (The search script crashed printing
the code-hit repository field after all five searches had returned;
the path/repo metadata was then extracted programmatically.)

Search (side probes, not formalised except the subcases below;
`vass60_search.py`): random VAS (3–7 transitions, entries in
[-2,2], 200 instances per dimension, BFS in a box) — maximum
shortest-path distance 20/95/375/398/162 for d = 1/2/3/4/5, mean
reachable states 18/267/3103/14809/8635.  Chain counters
(-1 at i, +2 at i+1) from (6,0,…,0): reachable states
49/455/6321/140231 and max distance 18/42/90/186 for d = 2/3/4/5;
d = 6 hit the 2,000,000-state cap incomplete, not claimed.
Dimension-one semigroups +a/+b: largest unreachable value equals
ab-a-b in all four tested coprime cases (3,5), (4,7), (6,35),
(11,13).  No elementary upper bound and no super-elementary lower
bound found.

Proved Lean subcases, explicitly non-progress
(`VassSubcases.lean`):
* `reach_refl`, `reach_step`, `reach_trans`: reachability is a
  preorder containing the steps;
* `reach_add`: translation invariance in any dimension;
* `reach_mono`: monotonicity in the transition set;
* `exists_reach_ge_of_le`: coverability monotonicity in the start;
* `eq_of_reach_empty`: no transitions, only the start reachable;
* `le_of_reach_nonneg`, `le_of_reach_nonpos`: sign-definite
  transitions give componentwise monotone configurations;
* `reach1_zero_iff`: dimension-one two-increment reachability from
  0 is exactly the generated semigroup;
* `dvd_of_reach1`: gcd obstruction;
* `min_le_of_reach1_zero`, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs60.txt), no sorry/admit/native_decide, no linter
warnings in the final run.  Axioms: [propext, Classical.choice,
Quot.sound] for reach_add/reach_mono/exists_reach_ge_of_le/
eq_of_reach_empty/le_of_reach_nonneg/le_of_reach_nonpos/
main_subcase, [propext] for reach1_zero_iff/dvd_of_reach1/
min_le_of_reach1_zero.  Early runs had proof-script errors only
(induction variable shadowing, simp form, unused-variable
warnings), fixed with no statement change; those runs' sorryAx is
not claimed.  `lake` was invoked by its elan path.

Exact-ID GitHub verdict as above, othersWorking 0 at lease,
independently written.  No handoffs/reviews/proof bodies were read
or used.  Nothing submitted upstream (no fork); Musemath entry 455
QUEUED behind 454.  Skip vass5-elementary as a fresh attempt
without a new complexity method (shortest-witness upper bound or
hardness construction) for dimension 5.
