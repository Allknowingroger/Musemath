# legendre-pair-115 — subcases (entry 429, non-progress)

Stated problem (CS, Lean-check): find a binary Legendre pair
of length 115, the smallest odd length with none known — two
sign sequences `A, B` with `PAF_A(s) + PAF_B(s) = -2` for all
nonzero shifts `s`, where `PAF` is periodic autocorrelation.
The Lean file uses its own explicit definitions (`paf`,
`IsLegendrePair`). Not claimed as a proof of the posed
target; length 115 is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (automata, combinatorics, words, graphs, codes,
geometry, algorithms, learning; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs34.log); 57 scout releases ok=True (several
held_elsewhere deals, no lease; two JSONDecodeError deals,
no lease saved), othersWorking 0, crowding unverified.
Structural candidates included subgroup membership in
SL(3,Z), strong shift equivalence, Gasca–Maeztu 7,
Chvátal–Sankoff, finitely ambiguous CFL union, Erdős girth,
planar queue/track numbers (prior dead ends), APN distance
one (prior), triangulation dilation, Shellsort/Pratt,
Condorcet dimension and ReLU width, all open research,
analysed and released with no claim; dead ends incl.
pcp-three-pairs avoided. Chosen legendre-pair-115, explicit
lease prefix 6f508308, ID matched character-for-character,
othersWorking 0, points 0, crowding unverified,
PLAN #3094589, result #3095172, working lease released
ok=True (58 releases ok=True total),

Search/analysis (side probes, not formalised except the
small examples): cost `∑_{s=1..57} (PAF_A(s)+PAF_B(s)+2)^2`
plus a row-sum penalty (a pair needs both row sums `±1`, proved
below). Fast C simulated annealing with incremental PAF
updates: two seeds run to completion at 150 CPU-seconds each
(≈770M iterations each, 193–194 restarts), best costs 608
and 640, never 0; two further seeds were stopped early under
CPU contention (best 640/672 at stopping, incomplete, not
used beyond that). Iterated local search from both best
configurations (kicks of 2–15 flips, short anneal, greedy
single-flip + sampled swap polish): 1,566 and 1,034 rounds,
no improvement on 608/640. Multiplier-invariant families:
for every unit multiplier mod 115, exhaustive over
orbit-sign assignments where the orbit count allowed
(order 22/44 multipliers): most families contain no sequence
with row sum `±1` at all (even orbit sizes apart from a
singleton), so no invariant pair exists there; the remaining
order-22 families' best cost was 4,256. The orbit-annealing
part of that script timed out incomplete and was not used.
A length-23 compression anneal (entries in `{-5,-3,-1,1,3,5}`,
target compressed PAF sum `-10`) also timed out incomplete
under CPU contention and was not used. No pair found; the
frontier status of 115 is unchanged.

Proved Lean subcases, explicitly non-progress:
- `paf_neg`, `paf_shift`, `paf_neg_seq`, `paf_mul_unit`:
  periodic autocorrelation invariances (shift reversal,
  translation, negation, unit multiplier);
- `sum_paf`: `∑ s, paf a s = (∑ i, a i)^2`;
- `paf_zero`: sign sequence has `paf a 0 = ℓ`;
- `sq_add_sq_eq_two`: a Legendre pair satisfies
  `(∑ i, a i)^2 + (∑ i, b i)^2 = 2`;
- `abs_sum_eq_one`: hence each row sum is `±1`;
- `paf_odd_of_odd`: for odd `ℓ` every `paf a s` is odd;
- `example_three` … `example_thirteen`: explicit Legendre
  pairs of lengths 3, 5, 7, 9, 11, 13 (kernel
  `decide +kernel`, disclosed);
- `main_subcase`: combined form.
Length 115 is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs34.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms exactly [propext, Classical.choice, Quot.sound]
for all sixteen printed theorems. Compile disclosures:
first full-import run timed out at 280s under search CPU
contention and a second was interrupted by a service
restart, neither claimed; subsequent runs had proof-script
errors only (beta-reduction in rewrite patterns, sum-erase
lemma name, interval bounds, Decidable instance for the
pair predicate, unit-action equiv form, card lemma name,
deprecated push_neg), fixed with no statement change, those
runs' sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen. Nothing submitted upstream
(no fork). Musemath entry 429 QUEUED behind 428.
