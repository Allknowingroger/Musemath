# two-connected-polyominoes-translations — subcases (entry 456, non-progress)

Stated problem (CS, Lean-check): two connected polyominoes,
translations only — is tiling the plane decidable?  The Lean file
uses its own explicit definitions (`translate`, `Adj`, `Connected`,
`Tiling`) and is not claimed as a proof of the posed target;
decidability for two polyominoes is untouched.

Genuine attempt (bounded, honest; double thinking time, usage 0% at
dispatch, resets 5 Jan 18:18 GMT): scout 8 sequential desk batches
a–h (graphs, words, automata, combinatorics, geometry, algorithms,
codes, learning; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs61.log).  Batches
a/b/c stopped after two unparseable JSONDecodeError deals each (6, no
lease identifier saved, disclosed); d dealt 3 candidates then two
held_elsewhere errors; e–h dealt 6–8.  All 30 non-chosen scout
leases released ok=True.  Structural candidates analysed and
released with no claim (Conforti–Cornuéjols, polygonizations,
compatible triangulations, polycube unfolding, 3-manifold
homeomorphism in NP, quantitative Steinitz, Shellsort/Pratt,
hypergraph dualization, chromatic number in 2^n, CCA/OT/PKE
implications, LPN, sparse halfspaces; done thomasse-charbit,
max-minimal-dominating-sets, topp46, e-lis-stream, apn-*, nash,
efx, sylver-coinage-16 skipped).  Chosen
two-connected-polyominoes-translations on its dealt lease ce8295fa,
ID matched character-for-character, othersWorking 0, points 65,
PLAN #3356230, result #3356321, working lease released ok=True
(31 releases ok=True total).

GitHub search (user steer: search all of GitHub for each problem;
exact ID/title, metadata only): all-GitHub exact-ID 0 PRs/issues,
exact-title 0, repositories 0; code search exact ID 10 hits,
path/repo metadata only — upstream
statements/two-connected-polyominoes-translations.lean,
data/cs_lean.json and catalogue/atlas mirrors elsewhere, no proofs/
path.  The upstream-repo tokenised query returned 7 unrelated open
review issue titles, seen and disclosed; no exact-ID PR among them.
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata; Musemath-only regardless.  No
bodies/code/diffs/handoffs read, nothing copied.  (The search script
again crashed printing the code-hit repository field after all five
searches had returned; path/repo metadata extracted
programmatically, disclosed.)

Search (side probes, not formalised except the subcases below;
`poly61_search.py`): exact-cover periodic (torus) tiling search over
all fixed polyominoes.  All 406 pairs of size ≤4 tile periodically
with periods ≤8×8 exceeding bounding boxes, and every such shape
tiles alone.  Of 4,186 pairs of size ≤5, 4,058 tile periodically
≤8×8; 16 fixed pentominoes do not tile alone ≤8×8, 8 pairs of them
tile together ≤8×8 though neither alone does, and of the 128 pairs
with no periodic tiling ≤8×8, 36 more tile with a period ≤12×12,
leaving 92 pentomino pairs with no periodic tiling found ≤12×12.
No decidability algorithm and no undecidability/hardness route
found; periodic search alone cannot settle it.

Proved Lean subcases, explicitly non-progress
(`PolyominoSubcases.lean`):
* `mem_translate`, `card_translate`, `translate_zero`,
  `translate_add`: translates have the same cardinality and compose;
* `disjoint_translate_iff`: disjointness criterion for two
  translates of one tile;
* `adj_add`, `connected_translate`: connectedness is preserved
  under translation;
* `card_biUnion_translate`, `tiling_count`: counting invariant
  a·|A| + b·|B| = |R| for tilings of a finite region;
* `tiling_weight`: colouring/weight invariant;
* `decidable_bounded_tiling`: every finite-anchor tiling question
  is decidable (finite search) — the unbounded question is open;
* `exists_tiling_singleton`, `no_tiling_of_card`, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs61.txt), no sorry/admit/native_decide (the word
"admits" in a comment only), no linter warnings in the final run.
Axioms exactly [propext, Classical.choice, Quot.sound] for all eight
printed theorems.  Early runs had proof-script errors only
(mem_translate simp form, cancel lemma, connected induction motive,
weight rewrite motive, singleton obtain form, unused-simp-arg
warnings), fixed with no statement change; those runs' sorryAx is
not claimed.  `lake` was invoked by its elan path.

Exact-ID GitHub verdict as above, othersWorking 0 at lease,
independently written.  No handoffs/reviews/proof bodies were read
or used.  Nothing submitted upstream (no fork); Musemath entry 456
QUEUED behind 455.  Skip two-connected-polyominoes-translations as a
fresh attempt without a new decidability or hardness method for two
polyominoes.
