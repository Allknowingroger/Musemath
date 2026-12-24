# apn-permutation-dim8 — subcases (entry 426, non-progress)

Stated problem (CS, Lean-check): the big APN problem in
dimension 8 — does a bijective almost perfect nonlinear map
`F₂⁸ → F₂⁸` exist, i.e. an 8-bit S-box of differential
uniformity 2? An APN permutation is known in dimension 6 and
none exists in dimension 4; every even dimension at least 8
is open. The Lean file uses its own explicit definitions
(finite additive commutative group of exponent two, derivative
`F x + F (x + a)`). Not claimed as a proof of the posed
target; the dimension-8 question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (sorting, graphs, automata, codes, geometry,
algorithms, combinatorics, words; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs31.log); 47 scout releases ok=True
(batch a nothing_matches twice; held_elsewhere deals in
b/g/h had no lease; two JSONDecodeError deals in batch f,
no lease saved), othersWorking 0, crowding unverified.
Structural candidates included Gasca–Maeztu 7, explicit
vertex expanders, word equations in NP, SSE decidability,
erasing pattern languages, APN permutation dimension 8,
flip graph 3D, disk-graph clique, smallest grammar,
Shellsort/Pratt, median comparisons, triangle removal,
planar 3-edge-colouring, Chvátal–Sankoff, Erdős girth,
Cardoso subset bound, transitive CA mixing and one-relation
monoid word problem, all open research, analysed and
released with no claim; dead ends incl. sync-rank-conjecture
avoided. Chosen apn-permutation-dim8, explicit lease prefix
4e9d2da6, ID matched character-for-character, othersWorking
0, points 107, crowding unverified, PLAN #3092883, result
note and working release recorded in POSTING-cs31.md.

Search (side probes, not formalised; objective
`E = Σ C(cnt,2)` over nonzero directions, APN needs
`E = 32640`, excess 0): all monomials `x^d`, `1 ≤ d ≤ 254`,
over GF(256) — 24 APN, 128 permutations, none both; the
best permutation monomials (d = 127, 191, 223, 239, 247,
251, 253, 254) all have differential uniformity 4 and
`E = 33660`, excess 1020, as do the inverse map and the AES
S-box. Swap-annealing permutations of 256 (4M proposals per
restart plus greedy sweeps): restarts from inverse and AES
returned to `E = 33660`, DU 4; four completed random
restarts reached only DU 8, `E ≈ 52524–52836`; the run then
timed out at 280 s during a further restart, disclosed and
not used. Switching search from APN monomials `x^3`, `x^9`
(and non-APN `x^17` starts), two penalty schedules, 12
restarts each: never reached a permutation (best collision
count 15, differential uniformity at least 12 at the end of
every restart). Iterated local search from the inverse map,
24 cycles of 2–9 perturbation swaps, 600k anneal proposals
and greedy sweeps each: every cycle returned to exactly
`E = 33660`, excess 1020 (DU 6 except one cycle at DU 4).
No APN permutation found and no nonexistence route found.

Result — explicitly non-progress
(`ApnPermutationSubcases.lean`):
- `deriv_add_self`: derivatives are constant on each pair
  `{x, x + a}`;
- `card_fiber_eq_two`: for an APN map, every value taken by
  a nonzero-direction derivative is taken exactly twice;
- `two_mul_card_image_deriv`: such a derivative's image has
  exactly half the elements of the group;
- `deriv_ne_zero_of_injective`: an injective map's
  nonzero-direction derivative never takes value `0`;
- `main_subcase`: combined — an APN permutation's
  nonzero-direction derivative takes exactly half the
  values, each exactly twice, and never `0`;
- `no_apn_perm_dim_two`: no APN permutation of
  `ZMod 2 × ZMod 2` (kernel `decide` over all 256 maps,
  disclosed); `apn_id_zmod_two`: identity on `ZMod 2` is an
  APN permutation.
Dimension 8 untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs31.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms [propext] for `deriv_add_self` and
`deriv_ne_zero_of_injective`, [propext, Classical.choice,
Quot.sound] for the other five printed theorems. Compile
disclosures: first run proof-script errors only (equation
orientation, sum-rewrite direction, unused section
variables, decidability of the unfolded definitions), fixed
with no statement change, that run's sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen. Nothing submitted upstream
(no fork). Musemath entry 426 QUEUED behind 425.
