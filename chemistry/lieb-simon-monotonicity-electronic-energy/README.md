# lieb-simon-monotonicity-electronic-energy — non-progress subcases (entry 626)

Left to Solve chemistry iteration 36 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk outage):
whether the electronic energy of a neutral molecule always
rises when it is stretched (Lieb–Simon monotonicity). That
problem is untouched here: no proof or counterexample for
general molecules is given, and the precise stretching
convention (all internuclear distances scaled, nuclear
repulsion excluded from the electronic energy) is not pinned.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved, dealing stopped
under the two-consecutive-outage rule; no working lease,
PLAN/result notes, or release were possible. Chosen from
stored catalogue ID/title metadata, avoiding chem1–35
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: three candidates were searched first and dropped as
review-crowded on exact-ID review titles only
(`onsager-rod-fluid-minimisers-are-uniaxial`,
`peierls-odd-carbon-rings-critical-temperature`,
`hartree-fock-electron-gas-uniqueness-positive-temperature`;
titles only seen, nothing read or used). For the chosen
problem, upstream exact-ID returned 1 result, 0 exact; the
all-of-GitHub exact-ID issue search then hit a GitHub 403
rate limit and that search scope was stopped — no further
GitHub queries this iteration. Verdict: **crowding partly
unverified** — no exact-ID issue upstream by the metadata
obtained, all-GitHub/title/repository/code counts unverified;
Musemath-only regardless. No bodies/code/diffs/handoffs read
or used.

Deep search (`liebsimon36_search.py`,
`liebsimon36b_search.py`): variational electronic energies
(excluding nuclear repulsion) rose across every sampled
separation. H₂⁺ LCAO 1s with optimised exponent: −1.978208
at R = 0.1 rising to −0.600298 at R = 10 (united-atom limit
−2, separated −0.5), derivative positive at sampled points.
Heteronuclear one-electron LCAO (prolate-spheroidal
quadrature, coarse exponent grid): HeH²⁺ −4.130754 at
R = 0.25 to −2.125 at R = 8; LiH³⁺ −7.087892 to −4.625;
H₂⁺ cross-check matched the analytic integrals. H₂
Heitler–London Monte Carlo variational expectation:
−2.488951 ± 0.001433 at R = 0.5 rising to −1.125014 ±
0.000018 at R = 8 (separated 2H = −1). The one-dimensional
double-delta model is exactly monotone: energy −2 at R = 0
rising to −0.500045 at R = 10 for unit wells. Disclosure: a
first H₂ molecular-orbital Coulomb-integral multipole
computation failed its R → 0 calibration (J ≈ 0.000122
against the expected 5/8) and was discarded, replaced by
the Monte Carlo Heitler–London computation. Variational
upper bounds and model systems prove nothing for general
molecules.

Proved in `LiebSimonSubcases.lean`: total = electronic +
C/R shadow, nuclear repulsion antitone and midpoint-convex,
total-energy equality/increase criteria from electronic
gain; dilation trial bound T/λ² + V/λ, its value and
difference formula, virial case 2T + V = 0 giving bound
T(1/λ² − 2/λ) ≥ −T and energy −T < 0; minimum of two
charge-affine functions concave; charge-monotonicity and
Hellmann–Feynman sign shadows; double-delta decay rate
between g and 2g, strictly antitone in separation, hence
bound-state energy −k²/2 strictly rises under stretching;
united-atom energy at most separated-atom energy;
monotonicity stretch/midpoint shadows; two-centre potential
nonpositive; neutrality, search windows, scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem36.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twenty-four
printed theorems. Early runs proof-script errors only
(noncomputable definitions, midpoint rewrite form, implicit
function type in gain theorems, neg-div parsing, deprecated
push_neg, unused variables), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan
path from the main snapshot.

Entry 626 QUEUED behind 625; no posting/card attempted,
nothing upstream. Next entry 627. Skip
lieb-simon-monotonicity-electronic-energy as a fresh attempt
without a new general monotonicity proof or counterexample
method.
