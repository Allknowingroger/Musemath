# anti-recurrence-bounded — subcases (entry 441, non-progress)

Stated problem (CS, Lean-check): for a positive integral
coefficient vector `a = (a₁, …, aₖ)`, `k > 1`, the
anti-recurrence sequence `A` and its complementary sequence `B`
partition the positive integers and satisfy
`Aₙ = ∑ⱼ aⱼ B_{k(n-1)+j}`.  With `τ = ∑ⱼ aⱼ`, is the discrepancy
`Aₙ - (kτ + 1)n` bounded?  Known for all-ones vectors and under
an `A₁` bound; open in general.  The Lean file uses its own
explicit definitions (`tau`, `Rec`, `disc`) and is not claimed
as a proof of the posed target; boundedness is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (information, probability, networks, algebra,
topology, data, computation, number; Lean-check), statement
lines only via allowlist extraction, lease IDs saved immediately
(leasescs46.log); 20 scout releases ok=True (batches b/c/d/e/h
nothing_matches twice, held_elsewhere deals in a/g with no
lease), othersWorking 0, crowding unverified.  Structural
candidates included locally decodable codes, secure two-party
computation, one-way functions in NC⁰, incremental topological
ordering, dynamic matching, rectangle Delaunay chromatic number
and polyomino tiling, all open research/unformalized, analysed
and released with no claim; dead ends incl.
de-bruijn-minimum-discrepancy, APN degree and Shannon capacity
avoided.  Stored catalogue reused for the chosen candidate,
leased explicitly.  The extracted statement was a placeholder
skeleton, withheld.

Search (side probes, not formalised; `antirec46_search.py`):
finite-horizon stabilisation (iterate: `B` = complement of the
current `A`-set, `A` recomputed from `B`-blocks; converged in
3–7 iterations, recurrence and strict increase checked exactly):
* All coefficient vectors `k = 2`, `aᵢ ≤ 5` (25 vectors),
  `n ≤ 300`: worst discrepancy range width 14, at `(5,5)`
  (`d ∈ [-14, 0]`).
* All `k = 3`, `aᵢ ≤ 5` (125 vectors): worst width 18, at
  `(5,5,5)` (`d ∈ [-26, -8]`).
* All `k = 4`, `aᵢ ≤ 5` (625 vectors): worst width 23, at
  `(5,5,5,5)` (`d ∈ [-44, -21]`).
* Selected larger vectors to `n = 5000` — `(1,5)`, `(5,1)`,
  `(1,10)`, `(10,1)`, `(3,7)`, `(1,1,10)`, `(10,1,1)`,
  `(2,3,5,7)`, `(1,1,1,1)`, `(5,5,5)` — discrepancy window
  ranges (width per 1000 terms) were stable across all five
  windows (e.g. `(1,10)`: 16,16,16,17,16; `(2,3,5,7)`:
  19,20,19,20,19), with no growth.  Minimum `A`-gaps matched
  the proved `kτ` bound exactly in the worst cases above.
No counterexample and no general boundedness proof was found;
the rank identity below expresses the discrepancy through the
ranks `t_m`, but bounding those ranks is exactly the open core.
No handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.

Proved Lean subcases, explicitly non-progress
(`AntiRecurrenceSubcases.lean`):
* `strictMono_add_le`: strictly monotone naturals grow by at
  least the index increment;
* `gap_le`: the `A`-gap is at least `kτ`;
* `disc_drop`: the discrepancy drops by at most `1` per step;
  `disc_drop_iter`: at most `t` over `t` steps;
* `lower_bound`: `A (n+1) ≥ A 1 + n * kτ`;
* `gapB_le`, `gap_upper`: a uniform `B`-gap bound `G` bounds
  the `A`-gap by `k * G * τ`;
* `disc_identity`: exact discrepancy identity in terms of the
  ranks `t m` with `B (m+1) = (m+1) + t m`;
* `example_tau`; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs46.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms [propext, Quot.sound]
for `strictMono_add_le`, [propext] for `gapB_le`,
[propext, Classical.choice, Quot.sound] for the other eight
printed theorems.  Early runs had proof-script errors only
(a `Finset.sum_mul` rewrite direction, a redundant
`sum_add_distrib` rewrite, two unused `push_cast` tactics),
fixed with no statement change; those runs' sorryAx is not
claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  Nothing submitted
upstream (no fork); Musemath entry 441 QUEUED behind 440.
Skip anti-recurrence-bounded as a fresh attempt without a
rank-bounding / boundedness proof method.
