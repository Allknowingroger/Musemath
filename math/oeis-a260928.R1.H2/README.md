# oeis-a260928.R1.H2 — finite-range subcase (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ p : ℕ, p.Prime → 1000 < p →
  ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧
    x * (s ^ 2 - x) % p = 1

`A260928Subcase.lean` proves an honestly **non-progress**
subcase (theorem `A260928.h2_le_20000`): the conclusion for
every such prime `p ≤ 20000`. Definitions are standard
(`Nat.Prime`); no custom definitions besides H2 itself.
Primes `p > 20000` and the full H2 are untouched.

Proof outline: a witness table `(p, s, x)` with 2094 entries
(one per prime `1000 < p ≤ 20000`; `s ≤ 90`) is checked in
the kernel for entry validity (`0 < x < s ^ 2 < p` and the
congruence), plus a coverage check over `1001 ≤ n ≤ 20000`
in two chunks using an own trial-division primality test
whose completeness is proved (`isPrimeBool_of_prime`): every
prime in the range occurs as a first component of the table.
A bounded audit found no elementary full proof: the
congruence says the representative of `x + x⁻¹` modulo `p`
is a perfect square below `p`, a character/discrete-log
obstruction for arbitrary `p`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env
lean` from Musemath exit 0 (~2m18s; checker-output-23.txt in
the loop workspace), no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for `h2_le_20000`, [propext] for table checks, none for coverage checks. One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix 56c0ca68, PLAN note #2800931);
handoffs/reviews not read or used; independent work. Nothing
submitted upstream (no fork blocker) — this verified
subcase is queued as Musemath entry 211 behind entries
203–210, whose GitHub approval cards expired; it must not
be claimed posted until its push is read back verified.

Scouting disclosure: stored candidate metadata reused first
(oeis-a260928, oeis-a066674, oeis-a144590 finite-range
subcases at best; oeis-a082467, oeis-a092938 and others
unbounded), then eight fresh step-deal batches a–h (16 deals
each, statement lines only, programmatically filtered;
JSONDecodeError deals c0, d13, g11, g13; some deals returned
offline leases with no release route; all other scout
releases ok=True; no proof/PR/reduction/handoff bodies
read). Bounded audits not taken: OeisA108129 finite list
(witness search for `k * 2 ^ m - 1` prime stopped
incomplete, nothing claimed); OeisA195441 digit-sum step
looked provable in full via Bertrand, but explicit lease
returned `reported_solved_elsewhere`, so it was skipped and
no lease held; most other deals research-level or
definition-opaque. This stored candidate was then leased
by explicit identifier.
