# benzenoid-sombor-index-internal-vertices — non-progress subcases (entry 607)

Left to Solve chemistry iteration 17. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
packing hexagons more tightly always lowers the Sombor index of a
benzenoid, equivalently whether the smallest Sombor index is
reached only by systems with the largest number of internal
vertices; catalogue metadata: a computer check of all benzenoid
systems with at most 9 hexagons, 6505 systems for 9 hexagons),
which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--16 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
three candidates were searched first and dropped as crowded --
`heisenberg-icosahedron-single-metamagnetic-transition`
(exact-ID review title claiming a written computer-assisted proof,
variant reduction path on upstream main; title/path only seen),
`fcc-or-hcp-one-switch-in-lennard-jones-exponents` (proof path on
upstream main, exact-ID review title), and
`hartree-fock-binds-a-negative-atomic-ion` (variant proof paths on
upstream main). A fourth, `tricyclic-graph-maximal-energy`, had an
exact-ID review title (no prior full proof found; title only seen)
and then its all-of-GitHub exact-ID issue search hit a GitHub 403
rate limit; the fixed search script stopped all further GitHub
queries in this scope at that point, so no repository/code queries
ran for it and the chosen problem was not searched -- crowding is
**unverified** for the chosen problem; Musemath-only regardless.
No bodies/code/diffs/handoffs read or used.

Deep search (`sombor17b_search.py`; a first version
`sombor17_search.py` counted hole systems too and was replaced by
the hole-filtered version): exact enumeration of free polyhexes
by growth with dihedral canonical forms, holes excluded. Counts
match the catalogue at h = 9 (6505 benzenoid systems, 67 hole
systems excluded) and extend to h = 10 (30086 systems, 404 hole
systems excluded). For every h up to 10 the Sombor-index ranges by
internal-vertex count are disjoint and strictly decreasing in the
internal-vertex count, and the minimum Sombor index occurs only
at the maximum internal-vertex count (h = 9: minimum 142.401599
at 8 internal vertices; h = 10: minimum 155.269556 at 10). The
counting formulas n = 4h + 2 - ni, m = 5h + 1 - ni, n3 = 2h - 2,
n2 = 2h + 4 - ni held for every enumerated system. No general
proof and no counterexample found.

Proved in `BenzenoidSomborSubcases.lean`: edge weights
2 sqrt 2, sqrt 13, 3 sqrt 2 for endpoint degrees (2,2), (2,3),
(3,3); edge-count formulas e23 = 6h - 6 - 2 e33 and
e22 = -h + 7 - ni + e33 from the count equations; vertex and
shared-edge counts; coefficient signs 5 sqrt 2 - 2 sqrt 13 < 0
and 3 sqrt 2 - 2 sqrt 13 < 0; Sombor formula affine in h, ni,
e33, and in the boundary excess u = e33 - (h + ni - 1);
antitonicity in e33 at fixed h, ni and in ni at fixed h, e33;
bounds h + ni - 7 <= e33 <= 3h - 3 and u <= 2h - 2 - ni;
internal-vertex bounds; the comparison
20 (2 sqrt 13 - 5 sqrt 2) < 2 sqrt 13 - 3 sqrt 2 (heart:
38^2 * 13 = 18772 < 18818 = 97^2 * 2), giving conditional
monotonicity: at fixed h, if ni rises by d > 0 and u falls by at
most 20 d, the Sombor index strictly falls; benzene and
naphthalene Sombor values; sqrt bounds; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem17.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-four
printed theorems. Early run proof-script errors only (nlinarith
hints for the conditional monotonicity, an unused-variable
warning), fixed with no statement weakening, that run's sorryAx
not claimed; lake by elan path from the main snapshot.
Entry 607 QUEUED behind 606, no posting/card attempted; nothing
upstream. Next entry 608.
