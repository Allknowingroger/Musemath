# fractran-23-no323 — subcases (entry 427, non-progress)

Stated problem (CS, Lean-check): the Fractran program
`[4/15, 1/6, 21/2, 1331/3, 5/7, 2/11]` started from `n = 2` —
does it ever halt? Equivalently, from `(x, y) = (1, 2)` iterate
`(x, y) → (3x/2 + 1, y + 2)` if `x` is even and
`(3(x-1)/2 + 2, y - 1)` if `x` is odd; is `y` ever negative?
Undecided, expected never to halt. The Lean file uses its own
explicit definitions (`stepX x = 3x/2 + 1` unifying both
branches, `stepY`, `orbit`). Not claimed as a proof of the posed
target; whether `y` ever goes negative is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (matrices, hashing, languages, verification,
compilers, streaming, robotics, vision; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs32.log); 14 scout releases ok=True
(matrices/hashing/compilers/streaming/robotics/vision
nothing_matches twice each; one held_elsewhere and one
JSONDecodeError deal with no lease saved), othersWorking 0,
crowding unverified. Structural candidates included
unambiguous CFG equivalence, conjunctive complement closure,
Madlener–Otto, indexed word problem, surjective CA periodic
points, deterministic timed separability, SSE decidability,
VASS reachability, BDD/FC, quadratic word equations, logic
capturing PTime, Seese, and EPPA for tournaments, all open
research, analysed and released with no claim; dead ends incl.
apn-permutation-dim8 avoided. Stored catalogue reused:
positivity-order6-wildberger-sequences returned proof_pending
(no lease); space-needle-power-of-two, bb33-holdout-397 and
lucys-moonlight-bb6 were leased, not chosen, and released
ok=True. Chosen fractran-23-no323, explicit lease prefix
52c5e2be, ID matched character-for-character, othersWorking 0,
points 65, crowding unverified, PLAN #3093717, result note and
working release recorded in POSTING-cs32.md.

Search/analysis (side probes, not formalised except the
10000-step segment): exact big-integer simulation in C
(`x' = x + (x >> 1) + 1`) for 2,000,000 steps — minimum
`y = 1`, attained only at `t = 1`; `y = 996429` at
`t = 2,000,000` with 998809 even terms (so `y ≈ t/2`, parity
near-equidistributed); longest odd run 18, longest even run
17; worst odd-run length minus twice the preceding even-run
length was 16, absorbed by the accumulated `y`. Other starts
are genuinely different: of `x₀ ≤ 2000` with `y₀ = 2`, 490 hit
`y < 0` within 2000 steps (e.g. `x₀ = 3, 5, 7`), and over a
2000-step horizon some `x₀ ≤ 200` need initial `y₀` up to 12,
so the specific start `(1, 2)` matters. Run structure: an odd
run starting at `x` has length exactly `v₂(x + 1)` and an even
run length exactly `v₂(x + 2)` (from the scaling identities
proved below), so run lengths are geometric with mean 2 and
the pair drift `2·(even run) − (odd run)` has mean 2; but
successive run lengths satisfy `a' = v₂(3^b w − 1)`-type
relations with no usable bound `a ≤ 2b + O(1)`, and
potential functions `y + α log₂ x`, `y + 2v₂(x + 2)`,
`y − v₂(x + 1)` are each monotone only within one run type.
No proof that `y ≥ 0` always, and no counterexample, was
found; going negative would require fewer than a third of
the terms even over some prefix, a Collatz-type parity
statement.

Proved Lean subcases, explicitly non-progress:
- `stepX_gt`, `orbit_x_ge`: `x` strictly increases, by at
  least 1 per step;
- `stepX_even_iff`: next term even iff `x ≡ 1` or `2 (mod 4)`;
- `orbit_y_add`: `y + t = y₀ + 3·(even terms among first t)`;
- `negative_imp_few_evens`: `y < 0` at time `t` forces
  `3·(evens) + 2 < t`;
- `odd_run_identity` / `even_run_identity`: `n` consecutive
  odd terms give `2ⁿ(xₙ + 1) = 3ⁿ(x₀ + 1)`; `n` consecutive
  even terms give `2ⁿ(xₙ + 2) = 3ⁿ(x₀ + 2)`;
- `odd_run_dvd` / `even_run_dvd`: hence `2ⁿ ∣ x₀ + 1`
  resp. `2ⁿ ∣ x₀ + 2`, bounding run lengths by
  `log₂(x₀ + 1)` resp. `log₂(x₀ + 2)`;
- `check_10000` / `y_nonneg_first_10000`: `y ≥ 0` for the
  first 10000 steps from `(1, 2)` (kernel `decide` over the
  explicit checker, disclosed);
- `main_subcase`: combined form.
Whether `y` ever goes negative is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs32.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms none for `check_10000`, [propext, Quot.sound] for
`orbit_x_ge`, `orbit_y_add`, `negative_imp_few_evens` and
`y_nonneg_first_10000`, [propext, Classical.choice, Quot.sound]
for the other six printed theorems. Compile disclosures:
early runs proof-script errors only (unfolding the `evens`
recursion and rewriting `stepY` in the induction step of
`orbit_y_add`), fixed with no statement change, those runs'
sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen. Nothing submitted upstream
(no fork). Musemath entry 427 QUEUED behind 426.
