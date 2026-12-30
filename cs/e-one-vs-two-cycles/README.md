# e-one-vs-two-cycles — non-progress subcases (entry 482)

Own explicit definitions, explicitly non-progress; whether every
MPC algorithm distinguishing one n-cycle from two disjoint
n/2-cycles needs Ω(log n) rounds is untouched.

Proved: cycle adjacency symmetric; every vertex has exactly two
neighbours in both C_{2m} and 2C_m (m ≥ 3); both instances have
the same vertex count; walks in the two-cycle instance preserve
the component label, so no walk crosses between the cycles; in
one cycle successor steps reach a + k for all k and every vertex
reaches every other; short intervals embed injectively
(2r < n), so radius-r balls have exactly 2r + 1 vertices in
either instance when 2r < m — small local views agree.

Side probes (not formalised, cycles87_search.py): exact
indistinguishable local radius is n/4 − 1 for n = 16..1024
(ball 2r + 1 = n/2 − 1 vertices); parallel random contraction
merges to the component count in mean 3.15/4.12/5.14/6.12 rounds
for n = 64/256/1024/4096 (one cycle; two cycles similar), about
(log₂ n)/2 — but that idealised model uses unbounded component
labels and does not respect the MPC local-memory constraint, so
it is not an o(log n) MPC algorithm. BFS diameter n/2 vs n/4.
No unconditional lower bound and no MPC algorithm found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs87.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext, Quot.sound] for symmetry/reachability theorems,
[propext, Classical.choice, Quot.sound] for neighbour counts,
cardinality, interval injectivity, ball card and main_subcase.
Early runs proof-script errors only (lemma names, NeZero
instances, ModEq cast forms, haveI linter), fixed with no
statement change, those runs' sorryAx not claimed; lake by elan
path. No handoffs/reviews/proof/PR bodies read or used.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 8 hits path/repo only (upstream data/cs_lean.json,
catalogue/dossier/atlas mirrors, no proofs/ path). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
