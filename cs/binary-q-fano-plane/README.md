# binary-q-fano-plane — subcases (entry 445, non-progress)

Stated problem (CS, Lean-check): is there a family of
3-dimensional subspaces of 𝔽₂⁷ such that every 2-dimensional
subspace is contained in exactly one member?  Such a family
would have 381 members (A₂(7,4;3) = 381, the binary q-analog
of the Fano plane / smallest open q-Steiner system); the
largest known packing has 333 members, a design would have
automorphism group of order at most 2, and existence is open.
The Lean file uses its own explicit abstract definitions (a
member represented by the set of its seven 2-subspaces, or by
its seven nonzero vectors) and is not claimed as a proof of
the posed target; existence and non-existence are untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04
GMT "Double thinking time", loop restarted 2026-12-29 after
the usage reset, usage 0% at dispatch, resets 5 Jan 18:18
GMT): scout 8 sequential desk batches a–h (graphs, words,
automata, combinatorics, geometry, algorithms, codes,
learning; Lean-check), statement lines only via allowlist
extraction, lease IDs saved immediately (leasescs50.log);
41 scout releases ok=True.  Batch a first hit a desk outage
(HTTP 503, two unparseable deals on each of two attempts,
disclosed; after a wait the retry dealt normally); batches
a/e/h stopped after two held_elsewhere errors.  othersWorking
0 in scouting, 1 at the explicit working lease, crowding
unverified.  Structural candidates included Erdős girth,
one-relation monoid word problem, bounded-CFL inherent
ambiguity, CFG multiplicity equivalence, transitive CA mixing,
explicit vertex expanders, Gasca–Maeztu 7, polycube unfolding,
edit distance, exact matching, smallest grammar, type-II
[72,36,16] code and APN problems, all open
research/unformalized, analysed and released with no claim;
dead ends incl. efx-existence-additive, max-minimal-dominating
sets, Thomassé–Charbit, surjective CA, sync-rank, shuffle
squares, Legendre pair 115, crooked/APN and de Bruijn avoided
as chosen target.

Search (side probes, not formalised except the counting
subcases; `qfano50_search.py`, `qfano50_search2.py`,
`qfano50_search3.py`, `qfano50_milp.py`): all 11,811
3-subspaces and 2,667 2-subspaces of 𝔽₂⁷ enumerated (each
2-subspace in exactly 31 members).
* Random greedy packing: best 228 of 200 trials;
  minimum-blocking greedy: best 265 of 20 trials.
* Singer cycle (multiplication by a primitive element of
  𝔽₁₂₈): 21 line-orbits of size 127; 9,144 members have their
  seven lines in distinct orbits (93 distinct orbit patterns),
  and no three patterns partition the 21 orbits — no
  Singer-cyclic design (consistent with the known
  automorphism bound).
* Annealed exact cover (K members, cost = sum over lines of
  C(count,2), 25 s each): best cost 6 at K = 280, 31 at
  K = 300, 72 at K = 320, 104 at K = 333; never 0.
* One-for-one swap local search from a random greedy packing
  (2,000 steps, ~109 s): reached a packing of 279 members,
  still far from the known 333.
* MILP packing formulation (11,811 binary variables, 2,667
  line constraints, HiGHS via SciPy, 150 s limit): incumbent
  only 149, dual bound 1,120, time limit reached with no
  branch-and-bound nodes processed — disclosed, not useful.
No design, no packing near 333, and no non-existence route
was found.

Proved Lean subcases, explicitly non-progress
(`QFanoSubcases.lean`):
* `seven_mul_card_le`: pairwise disjoint 7-sets number at
  most a seventh of the ambient cardinality;
* `card_le_381`: at most 381 members (2,667 lines, 7 each);
* `existsUnique_of_card_eq_381`: a 381-member packing is an
  exact cover, every line in a unique member;
* `point_degree_eq_21`: uniform point degree in a 381-member
  family of 7-point sets on 127 points is forced to be 21;
* `card_le_381_of_inter_le_one`: pair-counting bound for
  7-point sets on 127 points pairwise meeting in at most
  one point;
* `fano_example`: the classical Fano plane S(2,3,7) exists
  explicitly (decide +kernel disclosed);
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs50.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all seven printed
theorems.  Early runs had proof-script errors only (sum_comm
form, an unannotated univ type, Fano decidability/recursion
depth), fixed with no statement change apart from the Fano
example's filter-card formulation; those runs' sorryAx is
not claimed.  `lake` was invoked by its elan path as it is
not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 1 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 445 QUEUED behind 444.  Skip
binary-q-fano-plane as a fresh attempt without a new
construction (near-333 packing / exact-cover) or
non-existence method.
