# oeis-a151819.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `7 ≤ x < y`,
`Nat.factorial x + Nat.factorial y` is not a
square.  Bounded audit found no elementary
full proof.  This entry proves honestly
non-progress subcases:

* necessary conditions: for any prime `p` with
  `x < 2 * p` and `p ≤ x`, a square sum forces
  `y < 2 * p` and the rising-factorial product
  `(x+1) * ... * y ≡ -1 [MOD p]`;
* a witness-prime criterion: a prime `q`
  occurring to an odd power in
  `Nat.factorial x` with product not `≡ -1`
  modulo `q` rules out a square; in particular
  the `q = 2` case when `x` is odd or
  `x + 2 ≤ y` and `v₂(Nat.factorial x)` is odd;
* the conclusion for every `7 ≤ x ≤ 1000` and
  every `y > x`, by a 994-entry table
  `(x, p, ws)` in ten chunks, kernel-checked
  validity and coverage (6575 witness primes;
  exceptional pair `(10, 12)` checked modulo
  `11`; primality by own trial division, primes
  `≤ 347`, soundness proved; `v_q` by own
  Legendre-sum recursion).

`x > 1000` outside the criteria and the full
H2 are untouched.  Definitions are standard.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (48s;
checker-output-44.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice,
Quot.sound] for finite_range,
necessary_of_prime_mid, not_square_of_witness
and not_square_of_odd_v2, none for
table1_check/table1_cov.  `maxRecDepth` raised
and `decide +kernel` table checks disclosed.
Compile: proof-script errors only (prodMod
base case, entry projection substitution,
missing prime bound in chunk lemma), fixed, no
statement change.  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 22,
lease prefix 89e0cb5f, PLAN note #2999736,
result note #2999811, working lease released
ok=True); handoffs/reviews not read or used;
independent work.  Nothing submitted upstream
(no fork blocker).

Scouting disclosure: stored iteration-42/43
candidates assessed first (oeis-a266231.R1.H2,
oeis-a191858.R1.H2.R1.H2, oeis-a151819.R1.H2,
oeis-a230254.R1.H2.R1.H2,
oeis-a059965.R1.H2.R1.H2; scout leases released
ok=True), then four fresh sequential step-deal
batches a–d (cap ~8 set before scouting; 8
deals each; statement lines only,
programmatically filtered; JSONDecodeError
deals c0, d6; lease IDs saved to leases44.log
immediately; all scout releases ok=True;
oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read).
Assessed not taken: batch candidates
(open/research-level or definition-opaque,
e.g. Reinhardt cardinals, Jacobian conjecture,
Yang–Mills, odd-perfect form oeis-a353638;
stored oeis-a266231, oeis-a191858 and the
Goldbach-like pair noted).
