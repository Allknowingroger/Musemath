# cqa-primary-key-dichotomy — subcases (entry 465, non-progress)

Stated problem (CS, Lean-check): dichotomy for certain answers of
conjunctive queries under primary keys. The Lean file uses its own
explicit definitions (one relation, first attribute a primary key;
repairs are maximal consistent subsets; a query is an abstract
property of a repair) and is not claimed as a proof of the posed
target; the dichotomy is untouched.

Genuine attempt (double thinking time, usage 0% at dispatch, resets
5 Jan 18:18 GMT): scout 8 sequential desk batches a-h (scheduling,
packing, coloring, languages, verification, cryptography, databases,
compilers; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs70.log). Batches
a-d each stopped after two unparseable JSONDecodeError deals (8 such
deals, no lease identifier saved, disclosed); e/f dealt normally
(done problems two-rule-termination, positivity-order-6,
path-query-determinacy-union-views, crooked-nonquadratic,
binary-q-fano-plane skipped); g/h two nothing_matches each.
14 scout releases ok=True. Chosen cqa-primary-key-dichotomy explicit
lease ffb95661, ID matched character-for-character, othersWorking 0,
points 65, PLAN #3358570, result #3358627, working lease released
ok=True (15 total). Structural candidates analysed/released, no
claim: every-real-k-below-random, simple-minimal-pair-k,
asser-spectrum-complement, CPA/CCA, LDCs, two-server PIR,
sublinear MPC, type-II code 72.

GitHub search (all of GitHub, exact ID/title, metadata only):
upstream exact-ID 0 PRs/issues, all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 9 hits, path/repo only — upstream
data/cs_lean.json, dossier/catalogue/atlas mirrors elsewhere, no
proofs/ path. Verdict: non-duplicate, not crowded by exact search,
no proof on main by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, cqa70_search.py, exact repair enumeration):
all 27 instances with 3 keys and values in {0,1}: 54 fact queries
certain, 54 possible-but-not-certain, two-key equality certain in 6
instances and possible-but-not-certain in 15, self-join with unequal
values possible in 0. Repair counts 2^n for n binary key groups.
All-equal-values query over random instances: certain 0/2000
(n=8, 3 values), 0/500 (n=12), 0/100 (n=14), though sometimes
possible. Monochromatic-edge query certain for K4-K7 with 3 colours
(equivalently not 3-colourable); random G(8,0.4) certain 36/200,
G(10,0.4) 98/200. No dichotomy route found.

Proved Lean subcases, explicitly non-progress:
exists_repair_containing (every fact lies in some repair);
exists_repair; isRepair_self; eq_of_isRepair_of_consistent
(consistent instance is its unique repair);
certain_iff_of_consistent; certain_mono; certain_and; possible_or;
possible_of_certain; certain_fact_iff (fact certain iff key group a
singleton); possible_fact; certain_exists_of_mem;
not_possible_selfjoin_neq; certain_of_repair_subset; main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs70.txt), no
sorry/admit/native_decide, no linter warnings final, axioms exactly
[propext, Classical.choice, Quot.sound] for all nine printed
theorems; early run linter warnings only (unused section variables /
simp argument / variable names), fixed with no statement change;
lake by elan path. No handoffs read/used.

Entry 465 QUEUED behind 464, no posting/card attempted; nothing
upstream. Next entry 466. Skip cqa-primary-key-dichotomy as fresh
attempt without a new dichotomy/complexity-classification method.
