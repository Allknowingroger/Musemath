# apn-degree-n — subcases (entry 430, non-progress)

Stated problem (CS, Lean-check): can an almost perfect
nonlinear (APN) map `F₂ⁿ → F₂ⁿ` have full algebraic
degree `n`?  The Lean file uses its own explicit definitions
(`deriv`, `IsAPN`, `topCoeff`).  Not claimed as a proof of
the posed target; the general question is untouched.
Full degree is equivalent to the top ANF coefficient
`topCoeff F = ∑ x, F x` (xor of all values) being nonzero.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (approximation, distributed, quantum, logic,
geometry, learning, codes, algorithms; Lean-check),
statement lines only via allowlist extraction, lease IDs
saved immediately (leasescs35.log); 56 scout releases
ok=True (several held_elsewhere deals, no lease; one
JSONDecodeError deal, no lease saved), othersWorking 0,
crowding unverified.  Structural candidates included
Best Fit random order, online makespan many machines,
telephone broadcast approximation, Santa Claus LP gap,
LOCAL colouring/matching, CCV/DFS in NC, BPP vs BQP and
other quantum class questions, positivity of recurrences,
rectangle Delaunay chromatic number, triangulation
dilation, sample compression, Condorcet dimension,
two-sided Simes, key agreement from one-way functions,
smallest grammar, edit distance and Shellsort/Pratt, all
open research, analysed and released with no claim; dead
ends incl. legendre-pair-115 and srs-aaa-babb avoided.
Chosen apn-degree-n, explicit lease prefix 4ce353de, ID
matched character-for-character, othersWorking 0,
points 65, crowding unverified, PLAN #3095448,
result #3095956, working lease released ok=True
(57 releases ok=True total).

Search/analysis (side probes, not formalised except the
dimension-two example): exhaustive enumeration n=2
(192 APN maps, all degree 2) and n=3 (688,128 APN maps,
all degree exactly 2, top coefficient always 0).
Monomial APN maps: every exponent for n=3..8 and
Gold/Kasami/Welch/Niho/inverse candidate exponents for
n=9..12 — top coefficient always 0, degrees at most
n−1 (inverse in odd dimension attains n−1).  Invertible
CCZ graph transforms (block-triangular, ML=0 and
coordinate-swap families, 20,000–30,000 trials per seed)
of Gold (n=4..8), inverse (n=5,7,9), Kasami (n=7,8) and
Welch (n=9) seeds: 48–2,989 valid APN functions per
seed, degrees at most n−1, top coefficient always 0;
an earlier unrestricted-transform run produced no valid
functions and a non-invertible variant was discarded
after APN re-checking, disclosed.  Annealed search
minimising derivative-collision excess with a penalty
for zero top coefficient: n=4 six restarts all stuck at
excess 6 with nonzero top coefficient, never APN;
n=5 restarts were killed incomplete and not used.
Sidon-graph backtracking with f(0)=0: n=3 complete
(86,016 APN maps, max degree 2); n=4 timed out
incomplete after 1,242,440 APN maps found, max degree
3 so far, not a complete enumeration.  No full-degree
example in dimension at least 3 and no proof that none
exists.

Proved Lean subcases, explicitly non-progress:
- `topCoeff_eq_sum_image_deriv`: for APN `F` and any
  nonzero direction `a`, `topCoeff F` equals the xor of
  the whole derivative image; a full-degree APN map has
  every derivative image xoring to the same nonzero value;
- `topCoeff_add_const`: output constants do not change
  the top coefficient in even cardinality;
- `topCoeff_comp_addMonoidHom`: additive output maps send
  the top coefficient to its image;
- `topCoeff_comp_bijective`: input bijections preserve
  the top coefficient;
- `topCoeff_eq_zero_of_bijective`: a bijective map on a
  group whose elements xor to zero has top coefficient
  zero, so cannot have full degree;
- `example_two_apn`, `example_two_topCoeff`:
  `(x, y) ↦ (x * y, x)` on `ZMod 2 × ZMod 2` is APN with
  top coefficient `(1, 0)` (kernel `decide +kernel`,
  disclosed), so dimension two attains full degree;
- `main_subcase`: combined form.
The general question in dimension at least 3 is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs35.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the
final run.  Axioms exactly
[propext, Classical.choice, Quot.sound] for all eight
printed theorems.  Compile disclosures: early runs had
proof-script errors only (fibre-equality subset
orientation, even-cardinality nsmul form, Decidable
instance for the APN predicate, unused-variable
warnings), fixed with no statement change, those runs'
sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen.  Nothing submitted upstream
(no fork).  Musemath entry 430 QUEUED behind 429.
