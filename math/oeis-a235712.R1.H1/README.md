# oeis-a235712.R1.H1 — finite-range subcase (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
  ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2 ^ p + 1 : ℕ) : ZMod q)

`A235712Subcase.lean` proves an honestly **non-progress**
subcase: the conclusion for every such prime `q ≤ 20000`
(theorem `A235712.h1_le_20000`). Primes `q > 20000` and the
full H1 are untouched. Definitions are standard; no custom
definitions besides H1 itself.

Proof outline: an Euler-criterion lemma
(`not_isSquare_of_pow_mod_eq`): if `a ^ ((q - 1) / 2) % q = q - 1`
for a prime `q > 2`, then `a` is not a square in `ZMod q`,
since a square raised to `(q - 1) / 2` is `0` or `1`, never
`-1`. For each prime `q ≤ 20000` with `q % 5 = 1`, one of the
witness primes `5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43`
(in fact `p ≤ 29` suffices in this range) satisfies the Euler
criterion for `a = 2 ^ p + 1`; this is checked in the kernel
over two chunks of the range, with an own trial-division
primality test (completeness proved) to recognise the primes
`q` in the range. A bounded audit found no elementary full
proof: small witnesses work for most `q`, but adapting `p`
to arbitrary `q` faces a character/discrete-log obstruction.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~93s; checker-output-21.txt in
the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
[propext, Classical.choice, Quot.sound] for the headline
theorems. One Lean file, no claim.json. Crowding unverified
(desk metadata carries no open-PR count; othersWorking 0,
lease prefix cf1a9b25, PLAN note #2799569);
handoffs/reviews not read or used; independent work. Nothing
submitted upstream (no fork blocker) — this verified subcase
is queued as Musemath entry 209 behind entries 203–208, whose
GitHub approval cards expired; it must not be claimed posted
until its push is read back verified.

Scouting disclosure: five fresh step-deal batches a–e
(16 deals each, statement lines only, programmatically
filtered; JSONDecodeError deals a7, b5, d4; all scout
releases ok=True; no proof/PR/reduction/handoff bodies read).
Assessed hard/research/definition-opaque: most deals,
including oeis-a254576 totient step, oeis-a033919.R1.H1
(finite but witnesses can need huge exponents), and
oeis-a144590 prime-representation step. Disclosure: the
finite range was first attempted to q <= 50000 (five chunks);
that compile was OOM-killed (exit 137), so the bound was
reduced to q <= 20000 (two chunks). Earlier compile attempts
failed on proof-script errors only.
