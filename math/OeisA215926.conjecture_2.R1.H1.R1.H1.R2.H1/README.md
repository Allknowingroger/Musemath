# OeisA215926.conjecture_2.R1.H1.R1.H1.R2.H1 — FULL proof (entry 371)

Stated step H1: for odd `b ≥ 257` which is not a
prime power, a prime `r ∣ b` with
`¬ r ∣ σ 1 (b ^ 2 / r ^ (b ^ 2).factorization r) + 1`
and `σ 1 (b ^ 2) + 1 = 2 * b ^ 2`, every prime
`q > 2 ^ ((b ^ 2).log2 + 1)` satisfies `2 * b ^ 2 ≤ q`.

Genuine attempt (bounded, honest): eight sequential
scout batches a–h, statement-lines only, lease IDs
saved immediately to `leases183.log`; 64 scout
releases ok=True, working release ok=True, 65 total;
oeis-a092938/a188542 not re-leased.
Structural candidates analysed/searched, released,
no claim:

- oeis-a081237.R2.H1 (batch a) — Möbius symmetric
  pair `μ(n-k)=μ(n+k)=1` under a prime-factor
  hypothesis; hypothesis holds for 98 n<5000
  searched, all with witnesses, no elementary
  closure.
- Green14.W_3_18.R2.H2 (batch b) — asymmetric
  van der Waerden colouring iff `n ≤ 298` (even n);
  existence is monotone in steps of two, reducing
  to existence at 298 and nonexistence at 300, a
  large certificate, no elementary closure.
- mo-496788.R1.H1 (batch c) — prime `p>B`, `p≠r`,
  `p ∣ φ(2^r-1)`, `p² ∤ φ(2^r-1)`; Chebotarev-type
  existence, no elementary construction.
- wpc-prouhet-tarry-escott.R1.H2.R1.H3 (batch e) —
  disjoint positive multisets of size `m+1` with
  equal even power sums `2..2m`; no disjoint
  7-sets up to 22 for `m=6` searched, no
  parametric construction found.
- Rest definition-opaque or research/open.

Result — FULL proof, genuine progress
(`A215926Conjecture2H1.lean`): the hypotheses are
contradictory.  Write `b = r^e * m` with `r ∤ m`;
the quotient in the statement is `m^2`, and
multiplicativity gives
`σ 1 (b^2) = σ 1 (r^(2e)) * σ 1 (m^2)`.  Since
`σ 1 (r^(2e)) ≡ 1 [MOD r]`, the equation
`σ 1 (b^2) + 1 = 2 * b^2` forces
`r ∣ σ 1 (m^2) + 1`, contradicting the hypothesis.
Hence the conclusion holds vacuously for every q.

Lean/Mathlib 4.33.1, `lake env lean` exit 0 (6s
final, `checker-output-183.txt`), no
sorry/admit/native_decide (comment only), no
linter warnings. Axioms exactly
[propext, Classical.choice, Quot.sound] for
sigma_one_prime_pow_eq_one_add_mul/h1. Compile:
first run proof-script errors only (Prime vs
Nat.Prime argument, Coprime.pow argument form,
dvd_add_right argument order, one unused simp
argument), fixed, no statement change; that run's
sorryAx not claimed.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 7. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream
(no fork). Explicit lease prefix a6002200,
PLAN #3050330, result #3050368, working lease
released ok=True. Entry 371 QUEUED behind 370,
not posted. Usage ~63% at dispatch, 65% end,
resets 29 Dec 17:16 GMT.
