# oeis-a085068.R2.H4 — subcases (explicitly non-progress)

Stated H4: for `s % 3 ≠ 0`, there exists `j`
with `3 ∣ f^[j] (16*s+15)`, where
`f x = (4*x+2)/3` (natural division).
Bounded audit found no elementary full proof
(with `y = x+2` this is the floor dynamics
`y ↦ (4*y)/3`, hitting `y ≡ 2 [MOD 3]`).
This entry proves honestly non-progress
subcases:

* the conclusion for every `s ≤ 20000` with
  `s % 3 ≠ 0`, by a 13334-entry witness table
  `(s, j)`, `j ≤ 24`, in twenty-one chunks,
  kernel-checked validity and coverage;
* criterion: `s % 9 ∈ {1, 2}` gives `j = 1`;
* the shifted-dynamics identity
  `f x + 2 = (4*(x+2))/3`;
* necessary conditions: any witness has
  `j ≠ 0`, iterates strictly increase, and
  the witness value is at least `16*s+15`.

`s > 20000` outside the criterion and the full
H4 are untouched.  Definitions are standard.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (38s;
checker-output-47.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`, `#print
axioms` [propext, Quot.sound] for
finite_range, criterion_one, f_add_two,
iterate_strictMono, necessary_of_witness and
H4_subcase, none for table1_check/table1_cov.
`maxRecDepth` raised and `decide +kernel`
table checks disclosed.  Compile: first two
runs failed only on proof-script errors
(dispatch indentation, iterate unfolding);
fixed, no statement change.  One Lean file,
no claim.json.  Crowding unverified (desk
metadata carries no open-PR count;
othersWorking 0, points 8, lease prefix
526b5982, PLAN note #3001358, result note
#3001387); handoffs/reviews not read or used;
independent work.  Nothing submitted upstream
(no fork blocker).

Scouting disclosure: stored candidates
assessed first (oeis-a351458.R1.H2.R1.H1
sigma step and oeis-a081237.R1.H1 moebius
step, both definition-opaque in the dealt
statement lines), then eight fresh sequential
step-deal batches a–h (cap ~8 set before
scouting; 8 deals each; statement-lines only;
JSONDecodeError b5; lease IDs saved
immediately to leases47.log; all scout
releases ok=True; oeis-a092938 not
re-leased; no proof/PR/handoff bodies read).
Assessed not taken: open/research/
definition-opaque batch candidates.
