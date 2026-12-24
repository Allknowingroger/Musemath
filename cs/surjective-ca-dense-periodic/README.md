# surjective-ca-dense-periodic — subcases (entry 433, non-progress)

Stated problem (CS, Lean-check): let `F` be a one-dimensional
cellular automaton on the full shift over a finite alphabet
(`F(x)_i` depends only on `x_{i-r..i+r}` through a fixed local
rule) and suppose `F` is surjective.  Must the `F`-periodic
configurations (`F^p y = y` for some `p ≥ 1`) be dense, i.e.
agree with any given configuration on any given finite window?
(Blanchard–Boyle conjecture; known for closing CA, for
surjective CA with an equicontinuity point, and for linear CA.)
The Lean file uses its own explicit definitions (configurations
`ℤ → α`, temporal periodicity, window density of periodic
points, the shift, a radius-one local rule).  Not claimed as a
proof of the posed target; the general surjective case is
untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (strings, automata, graphs, words, codes,
combinatorics, geometry, algorithms; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs38.log); 49 scout releases ok=True
(batch a `nothing_matches` twice, several `held_elsewhere`
deals with no lease, one JSONDecodeError deal in batch h with
no lease saved), othersWorking 0, crowding unverified.
Structural candidates included Straubing–Thérien level 4,
one-relation monoid word problem, conjunctive complement
closure, Erdős girth, planar 3-edge-colourability, type-II
code 72, Chvátal–Sankoff, Gasca–Maeztu 7 and this problem,
all open research, analysed and released with no claim; dead
ends incl. boolean-identity, crooked/APN family, sync/shear,
Legendre pair 115, Thomasse–Charbit, primitive words, queue/
track and shuffle squares avoided as chosen targets.
Chosen surjective-ca-dense-periodic, explicit lease prefix
3e67f33a, ID matched character-for-character, othersWorking 0,
points 107, crowding unverified, PLAN #3097677, result note
and working-lease release recorded in POSTING-cs38.md.

Search/analysis (side probes, not formalised except the
structural subcases): exhaustive binary radius-one rules —
exactly 30 are surjective, by balanced preimage counts for
output word lengths 1..8 (counts stabilise at length 3:
70 / 34 / 30 rules balanced up to lengths 1 / 2 / 3).
For each surjective rule, temporal-periodic configurations
of period dividing `p ≤ 10` were computed exactly as
bi-infinite paths in the de Bruijn graph of length-`2p`
windows whose length-`2p+1` extensions satisfy
`F^p(centre) = centre` (iterative indegree/outdegree
pruning; an initial version pruning only outdegree, which
overstates coverage, was discarded and rerun).  Every
surjective rule covers all window patterns up to a width
growing with `p`: width 13 already at `p ≤ 7` for rules
51, 90, 105, 150, 165, 204; width 10 at `p ≤ 10` for rules
15, 85, 154, 166, 170, 180, 210, 240; width 8 for rules
30, 60, 86, 102, 135, 149, 153, 195; width 7 for rules
45, 75, 89, 101; width 6 for rules 106, 120, 169, 225,
improving to width 8 when extended to `p ≤ 12` (rules 45
and 89 likewise reach width 8 at `p = 11`).  Ring dynamics
(spatially periodic cycle configurations, periods `m ≤ 16`,
2,088,034 cycle configurations examined) cover all width-12
patterns for 22 rules and width 10 for the other 8
(30, 86, 106, 120, 135, 149, 169, 225).  No window pattern
resisted periodic extension in any test, and no general
proof route was found; the conjecture is untouched.

Proved Lean subcases, explicitly non-progress:
- `periodic_id`, `densePeriodic_id`: periodic points are
  dense for the identity;
- `densePeriodic_of_iterate_eq_id`: same for any map some
  positive iterate of which is the identity;
- `iterate_fixed`, `periodic_apply`: fixed points stay fixed
  under iterates; the image of a periodic point is periodic
  with the same period;
- `shift_iterate_apply`: `shift^[p] x i = x (i + p)`;
- `exists_shift_periodic_agree`: every configuration agrees
  on any prescribed window with a spatially periodic
  configuration of period `2w + 1`;
- `densePeriodic_shift_iterate`, `densePeriodic_shift`:
  periodic points are dense for every iterate of the shift;
- `shift_surjective`: the shift is surjective;
- `ca_shift_commute`: a radius-one CA commutes with the shift;
- `periodic_of_bijective_finite`,
  `periodic_of_surjective_finite`: on a finite configuration
  space a surjective map is bijective and every point is
  periodic (finite-ring analogue);
- `main_subcase`: combined form.
The general surjective case is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs38.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run.  Axioms: none for `iterate_fixed`, `periodic_apply`;
[propext] for `periodic_id`, `densePeriodic_id`,
`densePeriodic_of_iterate_eq_id`, `shift_iterate_apply`;
[propext, Quot.sound] for `shift_surjective`,
`ca_shift_commute`; [propext, Classical.choice, Quot.sound]
for the other six printed theorems.  Compile disclosures:
one `lake`-not-on-PATH invocation before checking; early
runs had proof-script errors only (iterate successor forms,
implicit alphabet in the iterate-multiplication step, a
finite-surjectivity lemma name), fixed with no statement
change, those runs' sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen.  Nothing submitted upstream
(no fork).  Musemath entry 433 QUEUED behind 432.
