# oeis-a059965.R1.H2.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `400 < n` (and `5 < n`), there
exist primes `p q r` with `p + q + r = n`
(ternary Goldbach form).  Bounded audit found
no elementary full proof.  This entry proves
honestly non-progress subcases:

* the conclusion for every `400 < n ≤ 20000`,
  by a 19600-entry witness table `(n, p, q)`,
  `r = n - p - q`, in twenty chunks,
  kernel-checked validity and coverage; every
  witness has `p ∈ {2, 3}` and `q ≤ 173`, and
  primality is certified by own trial division
  by all primes `≤ 149` (soundness proved);
* criteria: `n - 5`, `n - 7`, `n - 10` or
  `n - 12` prime (witness pairs `(2,3)`,
  `(2,5)`, `(3,7)`, `(5,7)`);
* families: `n = r + 5`, `n = r + 7` or
  `n = r + 10` with `r` prime, `400 < n`;
* necessary conditions on any witness:
  `6 ≤ n`, each prime `≤ n - 4`, and for even
  `n > 6` one of the primes equals `2`.

`n > 20000` outside the criteria/families and
the full H2 are untouched.  Definitions are
standard (`Nat.Prime`).

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (7m33s;
checker-output-45.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice,
Quot.sound] for finite_range, criterion_five,
family_five, necessary_of_witness and
H2_subcase, none for table1_check/table1_cov.
`maxRecDepth` raised and `decide +kernel`
table checks disclosed.  Compile: first run
failed only in necessary_of_witness
(`Nat.Prime.eq_two_or_odd` gives `p % 2 = 1`,
not `Odd p`; fixed via `Nat.odd_iff`, tested
standalone, no statement change), rerun
passed.  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 6,
lease prefix 0f50c645, PLAN note #2999929,
result note #3000375, working lease released
ok=True); handoffs/reviews not read or used;
independent work.  Nothing submitted upstream
(no fork blocker).

Scouting disclosure: stored candidates
assessed first (oeis-a266231.R1.H2,
oeis-a191858.R1.H2.R1.H2,
oeis-a230254.R1.H2.R1.H2,
oeis-a059965.R1.H2.R1.H2; releases ok=True
except oeis-a230254 scout deal
JSONDecodeError, no lease recorded), then
four fresh sequential step-deal batches a–d
(cap ~8 set before scouting; 8 deals each;
statement lines only, programmatically
filtered; JSONDecodeError deal b5; lease IDs
saved to leases45.log immediately; all other
scout releases ok=True; oeis-a092938 not
re-leased; no proof/PR/reduction/handoff
bodies read).  Assessed not taken: batch
candidates (open/research-level or
definition-opaque, e.g. Jacobian conjecture,
Navier–Stokes, Hadwiger, ABC quality);
stored oeis-a266231 (witnesses sparse/large),
oeis-a191858 (Oppermann-type) and
oeis-a230254 noted.
