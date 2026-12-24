# apn-distance-one — subcases (entry 424, non-progress)

Stated problem (CS, Lean-check): do there exist n ≥ 3 and
two APN functions F, G : F₂ⁿ → F₂ⁿ differing at exactly
one input (equivalently, is every APN graph a maximal
Sidon set)? Conjectured no; known impossible for plateaued
functions and the inverse map; general case open. The Lean
file uses its own explicit definitions (derivative,
derivative-fibre APN, Sidon graph, over an exponent-two
additive commutative group). Not claimed as a proof of the
posed target; the general question is untouched.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (strings, networks, logic, probability,
optimization, data, security, parallel; Lean-check),
statement lines only via allowlist extraction, lease IDs
saved immediately (leasescs29.log); 29 scout releases
ok=True (strings/networks/probability/security matched
nothing, stopped after two desk errors; held_elsewhere
deals had no lease), othersWorking 0, crowding unverified.
Structural candidates included weak 2-randomness, PV1 SAT,
right-linear confluence, Hindman colouring, K-degrees,
Gaussian mixtures, Borel games, Condorcet dimension,
Simes, sample compression, triangle detection, hypergraph
dualization, dynamic matching/connectivity, splay split,
LOCAL colouring, CONGEST SSSP, parallel max-flow, perfect
matching / DFS in NC, deterministic MIS and 2D sandpile,
all open research, analysed and released with no claim;
stored catalogue reused for the chosen candidate, dead
ends incl. decision-tree-vs-degree avoided. Chosen
apn-distance-one, explicit lease prefix b1a492b6, ID
matched character-for-character, othersWorking 0, points
65, crowding unverified, PLAN #3091870, result #3091962,
working release ok=True (30 releases ok=True total).
Search: exhaustive over all 8^8 functions F₂³ → F₂³ found
688,128 APN functions and 0 ordered distance-1 APN pairs;
power-map APN families (exponents 3, 5, 9, 17, inverse
where APN) for n = 3..6 have no distance-1 APN neighbour.
No general proof or example found.

Result — explicitly non-progress
(`ApnDistanceOneSubcases.lean`):
- `deriv_pair`: the derivative is constant on each pair
  {x, x+a};
- `apn_iff_sidon`: derivative-fibre APN is equivalent to
  the graph being Sidon (pair sums determine the pair);
- `neighbour_avoids_image`: if f and a one-point neighbour
  g (changed at p by d ≠ 0) are both APN, then for every
  nonzero shift a, f p + f (p+a) + d avoids the whole
  derivative image of f in direction a;
- `neighbour_pair_sums_avoid`: new pair sums from the
  changed point avoid pair sums of unchanged points;
- `apn_id_zmod_two`: identity on ZMod 2 is APN;
- `main_subcase`: Sidon equivalence and the neighbour
  condition combined.
General distance-one question untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs29.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms exactly [propext] for deriv_pair, and
[propext, Classical.choice, Quot.sound] for the other five
printed theorems. Compile disclosures: early runs
proof-script errors only (exponent-two hypothesis not
included by variable mechanism, cancellation orientation),
fixed with no statement change, those runs' sorryAx not
claimed. No handoffs, reviews, proof or PR bodies read or
used; nothing inadvertently seen. Nothing submitted
upstream (no fork). Musemath entry 424 QUEUED behind 423.
