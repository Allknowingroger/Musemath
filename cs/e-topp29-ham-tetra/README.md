# e-topp29-ham-tetra — non-progress subcases (entry 481)

Own explicit definitions, explicitly non-progress; whether every
convex polytope in ℝ³ has a vertex tetrahedralization whose dual
graph has a Hamiltonian path is untouched.

Proved: Hamiltonian path length/reversal, extension of a nodup
adjacent list, independent-set necessary condition
2|S| ≤ T + 1 for a Hamiltonian path, dual edge bound ≤ 2T from
maximum degree ≤ 4, face-count arithmetic I = 2T − m + 2,
cyclomatic number T − m + 3, tree dual graph forces T = m − 3,
singleton/pair Hamiltonian paths.

Side probes (not formalised, tetra86_search.py): Delaunay
tetrahedralizations of random sphere points, m = 8/10/12
(100 trials each), 14/16 (30 each) — dual graph always had a
Hamiltonian path (mean leaves ≤ 0.24, mean cyclomatic
2.72–10.30). Pulling (fan) tetrahedralizations, m = 8..20,
60 trials each — one m = 10 fan dual had no Hamiltonian path,
all others did; that is a failure of one tetrahedralization,
not a counterexample polytope. Antiprism-like Delaunay
k = 4/5/6, 60 each — always Hamiltonian. First search run
timed out at 280 s with no output (Hamiltonian DP too slow at
large m), rerun bounded; k = 8 antiprism run killed incomplete,
not claimed. No counterexample and no general construction found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs86.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext, Classical.choice, Quot.sound] for most printed
theorems, [propext, Quot.sound] for the face-count arithmetic,
[propext] for singleton/pair. Early runs proof-script errors
only (SimpleGraph import, unbound list variable, nodup-reverse
and adjacency-symmetry lemma forms, unused-variable warnings),
fixed with no statement change, those runs' sorryAx not claimed;
lake by elan path. No handoffs/reviews/proof/PR bodies read or
used.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 10 hits path/repo only (dossier/catalogue/atlas
mirrors, upstream data/cs_lean.json, no proofs/ path). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
