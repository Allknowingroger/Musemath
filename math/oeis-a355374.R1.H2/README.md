# oeis-a355374.R1.H2 — subcases (explicitly non-progress)

Step H2: ∃ K, ∀ k ≥ K, π(4^k) ≤ (2k+1) · #{primes p ≤ 4^k with
binary digit sum exactly k}.

This evidence does **not** prove H2 and claims no progress.
`A355374Subcases.lean` proves sorry-free: every prime p ≤ 4^k has
binary digit sum in 1..2k+1; the partition
π(4^k) = Σ_{j=1}^{2k+1} #{primes p ≤ 4^k : digit sum = j};
pigeonhole — some digit-sum class j (not necessarily j = k) satisfies
π(4^k) ≤ (2k+1) · (that class count); H2's inequality at k if the
j = k class is maximal among the classes; digitCount ≤ piCount,
piCount monotone, piCount k ≤ 4^k; exact counts
(π, digit) = (0,0), (2,1), (6,2), (18,6), (54,13) for k = 0..4 by
kernel `decide` (no `native_decide`; k = 5 decide exceeded the
heartbeat limit in a preliminary test and was not attempted in the
final file, disclosed), hence H2's inequality for k ≤ 4.  The
eventual threshold K is untouched.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0, no `sorry`/`admit`/`native_decide` (word
appears only in a comment), `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline theorems.
One Lean file, no claim.json.  Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0 at lease).  Handoff/review
bodies not read or used; independently written, no upstream code
read/copied; no Builds-on.  Nothing submitted upstream.
