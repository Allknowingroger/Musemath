# oeis-a056927.R1.H1.R1.H2 — finite-range subcase (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
∀ m : ℕ, 213 < m → Even m → ∃ p : ℕ,
  m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

`A056927Subcase.lean` proves an honestly **non-progress**
subcase: the conclusion for every even `m` with
`213 < m ≤ 2000` (theorem `A056927.h2_le_2000`). Even
`m > 2000` and the full H2 (Oppermann-type prime-gap
statement) are untouched. Definitions are standard; no
custom definitions besides H2 itself.

Proof outline: an 894-entry witness table `(m, p)`, `p`
the first prime above `m ^ 2` (always within `87` of
`m ^ 2` in this range), in six chunks, kernel-checked
for entry validity (`m ^ 2 < p < (m + 1) ^ 2` and `p`
prime by an own trial-division test over the primes
`≤ 2001`, soundness and completeness proved) plus
coverage over `214 ≤ m ≤ 2000`. A bounded audit found
no elementary full proof.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~3m26s;
checker-output-29.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only [propext, Classical.choice, Quot.sound]
for the headline theorems, [propext] for the table
check. `maxRecDepth` raised for the kernel `decide`
checks, disclosed in the file. One Lean file, no
claim.json. Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, lease prefix
554ba3d7, PLAN note #2806010); handoffs/reviews not
read or used; independent work. Nothing submitted
upstream (no fork blocker) — this verified subcase is
queued as Musemath entry 217 behind entries 203–216,
whose GitHub approval cards expired; it must not be
claimed posted until its push is read back verified.

Scouting disclosure: stored candidate (deal23f-14 from
an earlier iteration) reused after eight fresh
sequential step-deal batches a–h (16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals b2, e5, h6; offline deal f0 with
empty extracted statement; all scout releases ok=True;
no proof/PR/reduction/handoff bodies read). The first
batch-a attempt returned `too_many_leases` for all 16
deals (accumulated unreleased leases); a bulk release
script over stored lease files was killed before
finishing, so how many releases succeeded is unknown,
and one test release returned ok=None / not_active.
Disclosure: an explicit-lease test for
oeis-a092938.R1.H2 succeeded but its lease ID was not
saved, so that lease may still be live and could not
be noted or released; a second explicit lease attempt
returned held_elsewhere, so a092938 was dropped for
this iteration. Assessed hard/research/
definition-opaque: most fresh deals, including
Erdos850.erdos_850.R2.H1 (no witness y ≤ 99999 by
computation), mo-432432.R2.H1 (powerful-number
condition, no elementary finish), and
oeis-a064591.R1.H1.R1.H2.R1.H1 (odd-perfect Euler form).
Earlier compile attempts failed on proof-script errors
only (recursion depth, a misplaced `set_option`).
