# Erdos366.erdos_366.R3.H1.R1.H2 — structural result under assumed
# standard definition (entry 392, non-progress)

Stated step H2: for every `A B X Y : ℕ` with
`0 < A`, `0 < B`, `0 < X`, `0 < Y`,
`Nat.Full 2 (B ^ 2 * Y)` implies
`Nat.Full 3 (B ^ 3 * Y ^ 2)`.

Genuine attempt (bounded, honest): eight
sequential scout batches a-h, statement-lines
only, lease IDs saved immediately to
leases204.log; 64 scout releases ok=True,
working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched,
released, no claim:
- CarmichaelTotient.carchimaelTotient_bound.R1.H2
  (batch d) — closure under 6*prod(T)+1 /
  18*prod(T)+1 prime: minimal closure explodes
  (509 elements by iteration 3, max about
  2.4e35), so no finite-closed-set disproof and
  no elementary route to the huge product bound.
- wp-are-all-mersenne-numbers-of-prime-index-
  square-free.R1.H2.R1.H1 (batch c) — order of 2
  mod q^2 prime p with q = 1 mod 2p would give
  q^2 | 2^p-1 directly, so hypotheses are the
  whole content; 146 candidates q<300000 with
  prime order mod q all fail the lift to q^2,
  no witness and no elementary exclusion.
- oeis-a057368.R1.H3 (batch a) and
  oeis-a190274.R1.H2.R1.H2 (batch b) — prime
  witness statements hold for all cases
  searched below 5000, Dickson-type in general.
- Chosen target (batch g): exponent argument
  is elementary under the standard definition
  of k-full, but Nat.Full itself is
  definition-opaque here (see below).
Rest definition-opaque or research/open.

Disclosure: `Nat.Full` is not defined in the
extracted statement (desk payload carries only
the H2 line) and does not exist in pinned
Mathlib 4.33.1 (checked; a full-import probe
was killed incomplete as too slow and replaced
by source search, disclosed), so the definition
could not be extracted or verified.

Result — explicitly non-progress for the posed
target (`Erdos366H2AssumedDef.lean`): under the
assumed standard definition
`Full k n := ∀ p, p.Prime → p ∣ n →
k ≤ n.factorization p`, and also under the
prime-factors form (equivalence proved for
`n ≠ 0`), the H2 implication holds for all
`A B X Y` with the stated positivity, by
exponent arithmetic: for prime `p` with
exponents `b` in `B`, `y` in `Y`, `2*b+y` is
`0` or at least `2`, hence positive
`3*b+2*y` is at least `3`. Not claimed as a
full proof of H2 as posed.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(38s first run, 7s warm,
`checker-output-204.txt`), no
sorry/admit/native_decide at all, no linter
warnings. Axioms exactly
[propext, Classical.choice, Quot.sound]
full'_iff_full/factorization_sq_mul/
factorization_cube_mul_sq/h2_assumed_def/
h2_assumed_def', [propext, Quot.sound]
exponent_arith. Compiled first run, no
statement change.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 11. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Explicit lease prefix
3e46d465, PLAN #3062870, result #3063209,
working lease released ok=True. Entry 392
QUEUED behind 391, not posted. Usage 73% at
dispatch, resets 29 Dec 17:16 GMT; end figure
to be measured by parent.
