# oeis-a078611.R2.H1 — subcases (explicitly non-progress)

Stated H1: for prime `p` with `300 < p` and
`p % 4 = 1` (and `3 < p`), there exists `0 < k < p`
with `p - k` and `p + k` both prime (a symmetric
prime pair around `p`). Bounded audit: no
elementary full proof was found (prime-pair
strength). This entry proves honestly
non-progress subcases:

* the conclusion for every such prime `p ≤ 20000`,
  by a 19700-entry certificate table `(p, k, d)`
  over `p = 301..20000` in forty chunks of at most
  500, kernel-checked validity and coverage:
  witness entries (`k ≤ 486`) certify primality of
  `p - k` and `p + k` by an own trial-division test
  (divisors `2..200`, soundness proved), and
  non-witness entries certify `p % 4 ≠ 1` or give a
  proper divisor `d` of `p`;
* criteria: `p - 6, p + 6` prime, or
  `p - 12, p + 12` prime, each give the conclusion;
* necessary conditions on any witness `k`: `k` is
  even and `k ≤ p - 3`.

`p > 20000` outside the criteria and the full H1
are untouched. Definitions are standard
(`Nat.Prime`). Trial-division machinery adapted
from my own earlier entry oeis-a065382.R1.H2.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0
(checker-output-57.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range and H1_subcase, [propext, Quot.sound]
for criterion_six, criterion_twelve and
necessary_of_witness, none for table1_check and
table1_cov. Compile: first run failed on a
proof-script destructuring error only, fixed with
no statement change.
`decide +kernel` chunk checks and raised
`maxRecDepth` disclosed. One Lean file, no
claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 12, lease
prefix a2fda7e8, PLAN note #3008538, result note
#3008746, lease released ok=True);
handoffs/reviews not read or used; independent
work. Nothing submitted upstream (no fork blocker).

Scouting disclosure: stored leftovers assessed
first (research-level/definition-opaque), then
eight sequential step-deal batches a–h (cap ~8
set before scouting; 8 deals each;
statement-lines only; JSONDecodeError f1; lease
IDs saved immediately to leases57.log; all 63
scout releases ok=True; oeis-a188542 not
re-leased; a scout deal returned
oeis-a092938.R1.H2.R1.H2, released ok=True and
not taken or re-leased as a working problem; no
proof/PR/handoff bodies read). Assessed not
taken: open/research/definition-opaque batch
candidates, incl. oeis-a349661.R1.H2.R1.H1,
mo-379789.R1.H1 (finite, witness search
inconclusive), oeis-a282135.R1.H2.R1.H1,
Erdos677.erdos_677.R2.H2. oeis-a078611.R2.H1
leased explicitly.
