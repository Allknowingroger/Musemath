# g-price-of-stability-undirected-constant — non-progress subcases (entry 483)

Own explicit definitions, explicitly non-progress; whether the
price of stability in undirected network design games with fair
cost sharing is bounded by a constant is untouched.

Model: finitely many players, each choosing a finite set of
edges (abstracting a path), each used edge's cost split equally
among its users. Proved: harmonic-number basics (`H 2 = 3/2`,
`1 ≤ H k` for `k ≥ 1`, monotonicity, `H k ≤ k`); the exact
potential identity — a unilateral deviation changes
`Φ = ∑ e, c e * H (users e)` by exactly the deviator's cost
change; a potential minimiser is a pure Nash equilibrium, so
pure Nash equilibria exist; player costs sum to the social
cost; `social ≤ Φ ≤ H n * social`; hence some Nash equilibrium
has social cost at most `H n` times any given profile's social
cost. That is the classical harmonic/logarithmic bound, not a
constant bound.

Side probes (not formalised, pos88_search.py): exact enumeration
of all profiles and Nash equilibria on small complete graphs
(root plus players, all simple paths as strategies) with random
edge costs — 300 instances with 3 players: exact
best-Nash/optimum ratio mean 1.0173, median 1, max 1.2513;
40 instances with 4 players: mean 1.0210, median 1, max 1.1733
(potential-minimiser social/optimum max 1.2513 / 1.1737).
Hill-climbing edge costs (3 players, 4 restarts × 200 steps)
reached exact ratio 1.2906. Chain-sharing structured instances
ratio exactly 1. Disclosure: a first larger search run timed
out at 280 s with no output captured and was replaced by the
bounded version above. No growing lower-bound family and no
constant-bound argument found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs88.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all eleven
printed theorems. Early runs proof-script errors only
(noncomputable definitions, harmonic lemma forms, erase-sum
lemma name, cast/field forms, unused-variable warnings), fixed
with no statement change, those runs' sorryAx not claimed; lake
by elan path. No handoffs/reviews/proof/PR bodies read or used,
nothing inadvertently seen beyond the disclosed GitHub title.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 11 hits path/repo only (upstream
statements/g-price-of-stability-undirected-constant.lean and
data/cs_lean.json, dossier/catalogue/atlas mirrors, no proofs/
path). Disclosure: the upstream-scoped tokenised search returned
1 unrelated open review-issue title about a different
price-of-stability problem (title seen, no body read). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
