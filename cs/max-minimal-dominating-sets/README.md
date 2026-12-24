# max-minimal-dominating-sets — subcases (entry 403, non-progress)

Stated problem (CS, Lean-check): let `D(n)` be the
largest number of minimal dominating sets in a graph
with `n` vertices. Disjoint octahedra (`K_{2,2,2}`)
give `15^(n/6) ≈ 1.5704^n` (Kratsch); the
measure-and-conquer bound of Fomin, Grandoni, Pyatkin
and Stepanov gives `D(n) ≤ 1.7159^n`. They conjecture
that octahedra are extremal. Improve the upper bound,
prove the conjecture, or find one graph `G` with
`D(G)^6 > 15^|V(G)|`. The Lean file uses its own
explicit definitions (adjacency as a relation,
domination/minimality for finsets). Not claimed as a
proof of the posed target; neither bound is improved.

Genuine attempt (bounded, honest): 8 sequential desk
scout batches a–h (graphs, small, codes, logic,
complexity, quantum, learning, geometry; Lean-check),
statement lines only, lease IDs saved immediately
(leasescs8.log), 24 scout releases ok=True,
othersWorking 0, crowding unverified. Batches a/b/g/h
were truncated by repeated held_elsewhere desk errors
(a after 1 deal, b interrupted at 6 deals and released,
g/h after 2 deals each); rest open research/
unformalized (planar 3-edge-colourability, BB(6)
machines, APN degree, Seese, positivity order 6,
P vs NP variants, dihedral HSP, Sylver coinage 16,
Euclidean bipartite matching). Avoided dead ends
cwcode-18-6-5, binarycode-a-21-10, cwcode-27-8-5,
covering-array-binary-strength3, perm-supersequence-11,
binarycode-a-18-6, degdiam-8-2, sync-avoiding-word-2n-2,
shear-relation-all-rationals. Stored catalogue reused
for the chosen candidate. Chosen
max-minimal-dominating-sets explicit lease prefix
7e6c97f4, ID matched, othersWorking 0, points 65,
crowding unverified, PLAN #3083656.
Graph search: random graphs (300 starts per n, edge
probabilities 0.3–0.85, plus an octahedra-copy seed)
with edge-flip hill climbing and exact
minimal-dominating-set counts, n = 6..11: best counts
15, 22, 36, 54, 90, 132 — ratios 1.5704, 1.5552,
1.5651, 1.5577, 1.5683, 1.5588, none beating the
octahedra ratio; the n = 12 stage was killed
incomplete as too slow and not used. Upper bound and
conjecture resisted.

Result — explicitly non-progress
(`MinimalDominatingSubcases.lean`), formalising the
known lower-bound construction:
- `minDom_oct_iff`: in the octahedron `K_{2,2,2}`
  (parts `{0,1}`, `{2,3}`, `{4,5}`), minimal
  dominating sets are exactly the 2-element subsets
  (every pair dominates, no singleton does, and any
  larger set contains a dominating pair);
- `card_minDom_oct`: exactly `15 = C(6,2)` of them;
- `minDom_copies_iff`: a set in `k` disjoint copies
  is minimal dominating iff every fibre is;
- `card_minDom_copies` / `main_subcase`: `k` disjoint
  octahedra on `6k` vertices have exactly `15^k`
  minimal dominating sets.
Improving `1.7159^n`, the extremality conjecture,
and beating `15^(n/6)` are untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs8.txt; early runs proof-script
errors only — missing DecidableEq/decidability
instances, a substituted variable in the erase-pair
cases, an unspecified finset in `one_lt_card`, a
Prod.ext direction, equiv `where` syntax — fixed,
no statement change, those runs' sorryAx not
claimed; one invocation failed before checking,
lake not on PATH), no sorry/admit/native_decide,
no linter warnings in final run.
Axioms exactly [propext, Classical.choice,
Quot.sound] for all five printed theorems.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 65. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 403, CS iteration 8,
QUEUED behind 402.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
