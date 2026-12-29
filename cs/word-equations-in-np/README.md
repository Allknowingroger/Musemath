# word-equations-in-np — subcases (entry 460, non-progress)

Stated problem (CS, Lean-check): is satisfiability of word
equations over `{a, b}` in NP (equivalently, do satisfiable
equations always have polynomial-size certificates)?  The Lean
file uses its own explicit definitions (`Tok`, `Side`, `eval`,
`Satisfiable`, `BoundedSat`, `subst`, `check`) and is not claimed
as a proof of the posed target; NP membership is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0%
at dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk
batches a–h (graphs, words, automata, combinatorics, geometry,
algorithms, codes, learning; Lean-check), statement lines only
via allowlist extraction, lease IDs saved immediately
(leasescs65.log).  Batches a–e dealt 8/8/8/8/8 with one
`held_elsewhere` in a and e; f/g/h each stopped after two
consecutive unparseable JSONDecodeError deals (6 such deals, no
lease identifier saved, disclosed; a probe confirmed HTTP 503,
17 bytes, no lease).  All 38 non-chosen scout leases released
ok=True.  Structural candidates analysed and released with no
claim (Gasca–Maeztu 7, explicit vertex expanders, triangle
removal, Conforti–Cornuéjols, K6-minor-free homomorphism-
distinguishing closure, two-head two-way nondeterminism,
Cardoso subset bound, Lehnert, sync testing, co-context-free
period growth, SL(3,ℤ) subgroup membership, transitive CA
mixing, Erdős girth, one-polyomino decidability, polycube
unfolding, polygonizations, quantitative Steinitz, 3-manifold
homeomorphism in NP, compatible triangulations).  Chosen
word-equations-in-np by explicit lease c8384e40 after two
unparseable explicit-lease attempts during the 503 outage (no
lease identifier saved for those, disclosed), ID matched
character-for-character, othersWorking 0, points 107,
PLAN #3357302, result #3357377, working lease released ok=True
(39 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): upstream exact-ID 0 PRs/issues,
all-GitHub exact-ID 0, exact-title 0, repositories 0; code search
exact ID 9 hits, path/repo metadata only — upstream
statements/word-equations-in-np.lean and data/cs_lean.json,
catalogue/dossier/atlas mirrors elsewhere, no proofs/ path.
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata; Musemath-only regardless.  No
bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, `word65_search.py`, exact exhaustive
assignment search): 1,480 random two-variable equations (sides
2–5 tokens over {a,b,X,Y}), assignments of length ≤6 each:
632 satisfiable within the bound, minimal total solution length
at most 9 (two equations), median minimal total 1; 848 had no
solution with both words ≤6 (unsatisfiable or longer).  400
random three-variable equations, assignments ≤4: 194 satisfiable
within bound, largest minimal total length 8.  Commutation
families counted exactly (|X|,|Y| ≤7, free variable included):
Xa=aX and XXa=aXX and XaX=aXX and XbX=XXb each 2,040 solution
pairs; XY=YX 871; XYa=aXY 64.  No polynomial certificate bound
and no super-polynomial minimal-solution family found.

Proved Lean subcases, explicitly non-progress:
eval_append; eval_map_lit; satisfiable_of_eq / satisfiable_symm;
eval_subst; satisfiable_of_subst / satisfiable_of_rename
(satisfiability preserved backwards under substitution);
eq_replicate_of_append_singleton_eq (Xa=aX forces X=aⁿ);
replicate_comm; check_eq_true_iff (certificate checking by
evaluation); satisfiable_of_boundedSat; boundedSat_mono;
eval_length_le (evaluation length ≤ side length × certificate
bound); eval_length (exact length formula);
not_satisfiable_length_obstruction (Xa=aXb unsatisfiable);
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs65.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
[propext] for most printed theorems, none for boundedSat_mono,
[propext, Quot.sound] for eval_length, exactly
[propext, Classical.choice, Quot.sound] for the obstruction and
main_subcase; early proof-script errors only (substitution
unfolding, commutation substitution/rewrite loop, length
arithmetic), sorryAx not claimed; lake by elan path.  No
handoffs/reviews/proof/PR bodies read or used, nothing
inadvertently seen.

Entry 460 QUEUED behind 459, no posting/card attempted; nothing
upstream.  Next entry 461.  Skip word-equations-in-np as fresh
attempt without a polynomial-certificate construction or a
super-polynomial minimal-solution method.
