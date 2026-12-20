# oeis-a282459.R1.H1 — subcases (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
for `52 < n`, if `m = 2 * n + 1` satisfies `m % 15 = 0`
and restricted residue conditions modulo `7, 11, 13,
17, 19` (see `Hyp` in the Lean file), then there is
`k > 0` with `2 ^ k < m`, `m - 2 ^ k > 1` and
`m - 2 ^ k` not prime.

`A282459Subcase.lean` proves honestly **non-progress**
subcases:

* structural criteria: under the hypotheses, if
  `m % 11 ≠ 0` and `1035 < m`, or `m % 13 ≠ 0` and
  `4109 < m`, or `m % 19 ≠ 0` and `262163 < m`, the
  conclusion holds.  Reason: `2` is primitive modulo
  `11`, `13` and `19`, and every allowed nonzero
  residue is a small power of `2` modulo that prime,
  so some `2 ^ k` is congruent to `m` modulo the
  prime and `m - 2 ^ k` is a proper multiple of it;
* the conclusion for `52 < n ≤ 20000` under the full
  hypotheses: only 40 such `n` exist in the range
  (kernel-checked Boolean coverage computation over
  `53 ≤ n ≤ 20000`), each with an explicit witness
  `k` in the table.

The remaining case (`m` divisible by `11`, `13` and
`19`, large) and the full H1 are untouched.
Definitions are standard; no custom definitions
besides H1 itself (packaged as `Hyp`/`Concl`).

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (~16s;
checker-output-37.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for the
criteria and finite_range, none for coverage chunks.
`maxRecDepth` raised and `decide +kernel` used for
the ten coverage chunks, disclosed in the file. One Lean file, no
claim.json. Crowding unverified (desk metadata
carries no open-PR count; othersWorking 0, lease
prefix c7e826ec, PLAN note #2812633, result note
#2813318, working lease released ok=True);
handoffs/reviews not read or used; independent work.
Nothing submitted upstream (no fork blocker) — this
verified subcase is queued as Musemath entry 225
behind entries 203–224, whose GitHub approval cards
expired; it must not be claimed posted until its
push is read back verified.

Scouting disclosure: six fresh sequential step-deal
batches a–f (cap set before scouting; 16 deals each,
statement lines only, programmatically filtered;
JSONDecodeError deals a12, a15, b0, c6, e6, f15;
lease IDs saved to leases37.log immediately on each
deal; all scout releases ok=True; oeis-a092938 not
re-leased; no proof/PR/reduction/handoff bodies
read). Assessed not taken: mo-450483.R1.H2
(rational point search to denominator 30 found
none), oeis-a272336.R1.H2 and oeis-a300708.R1.H2
(representation subcases possible),
oeis-a056851.R1.H2 (factorial equation, no
elementary finish), oeis-a014092.R1.H2.R1.H2.R1.H2.R1.H2
(Goldbach-type; definition not verified),
oeis-a317058.R1.H2.R1.H2 (variant of iteration 24),
and other unbounded or definition-opaque candidates.
Compile disclosures: first attempts failed on
proof-script errors only (generic-`p` omega
divisibility replaced by `Nat.ModEq.dvd'`;
hypothesis-Bool simp/tauto timeout replaced by a
componentwise proof; single-range coverage `decide`
timeout replaced by ten chunked `decide +kernel`
checks), no statement change.
