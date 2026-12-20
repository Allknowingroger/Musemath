# oeis-a234972.R1.H1 — subcases (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q →
  q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 →
  ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

`A234972Subcase.lean` proves honestly **non-progress**
subcases: (1) the witnesses `p = 2` and `p = 3` never work
under the hypotheses (`3` and `7` are always squares in
`ZMod q`, by quadratic reciprocity, since `q % 4 = 3`,
`q % 3 = 2` and `q % 7 ∈ {3, 5, 6}`); (2) structural
criteria — if `q` is a square in `ZMod 31` then `p = 5`
works, and if `q` is a square in `ZMod 127` then `p = 7`
works (reciprocity again, `31 = 2^5-1`, `127 = 2^7-1`, both
`3` mod `4` like `q`); (3) the conclusion for every such
`q ≤ 50000`, by kernel-checked Euler-criterion witnesses
`p ≤ 29` over ten chunks of the range, with an own
trial-division primality test (completeness proved) to
recognise `q` and `r = (q-1)/2`. `q > 50000` outside the
structural criteria and the full H1 are untouched.
Definitions are standard; no custom definitions besides
H1 itself. A bounded audit found no elementary full proof:
any fixed finite set of witness primes only imposes
finitely many Legendre-symbol conditions on `q`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~1m57s;
checker-output-33.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] headlines,
[propext] chunk check. `maxRecDepth` raised for the
kernel `decide` checks, disclosed in the file. One Lean
file, no claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease prefix
28213d52, PLAN note #2809690); handoffs/reviews not read or
used; independent work. Nothing submitted upstream (no
fork blocker) — this verified subcase is queued as
Musemath entry 221 behind entries 203–220, whose GitHub
approval cards expired; it must not be claimed posted
until its push is read back verified.

Compile disclosures: first attempt with naive
kernel `pow` killed after ~6min, replaced by own binary
`powmod` with proved soundness; trial division restricted
to odd divisors; several proof-script errors fixed with
no statement change; haveI-style linter warnings.

Scouting disclosure: eight fresh sequential step-deal
batches a–h (16 deals each, statement lines only,
programmatically filtered; JSONDecodeError deals a0, b3,
d7, e10, g15, h14; lease IDs saved to leases33.log
immediately on each deal; all scout releases ok=True,
including g11 whose first release returned ok=None and
was retried once successfully; oeis-a092938 not
re-leased; no proof/PR/reduction/handoff bodies read).
Assessed not taken: oeis-a060464.R1.H1 (sum of three
cubes, no elementary identity found), oeis-a159351.R1.H2,
mo-161095.R3.H2 (no equality case found up to 3000, no
elementary proof), oeis-a243958.R1.H1 (finite Mersenne
range, certificate infeasible), oeis-a316141 lucas
definition opaque (stored, skipped).
