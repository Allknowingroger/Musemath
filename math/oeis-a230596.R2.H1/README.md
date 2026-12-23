# oeis-a230596.R2.H1 — subcases (explicitly non-progress)

Stated H1: for `100 ≤ n`, if `8 * n - 15`
and `8 * n + 17` are prime, there exist
`x y z p t` with `0 < x ≤ y ≤ z`,
`x + y + z = n`,
`x * y * z = t * (t + 1) / 2`, `p` prime,
`p ≠ 2` and `8 * x + 1 = p ^ 2`.
Bounded audit: the two primality
hypotheses constrain `n` only weakly
(small-modulus restrictions), while the
conclusion is a Diophantine splitting
condition; no elementary full proof was
found.  This entry proves honestly
non-progress subcases:

* the conclusion for every
  `100 ≤ n ≤ 20000` satisfying the
  hypotheses, by a 415-entry witness
  table `(n, x, y, z, p, t)` (every
  witness has `p ≤ 13`), kernel-checked
  validity, and coverage in ten chunks
  of width `1990`
  (last `1991`) (own trial-division
  primality by primes `≤ 401`, soundness
  and completeness proved);
* criteria with `x = 1` (`p = 3`) and
  `x = 3` (`p = 5`);
* necessary conditions: any witnesses
  have `p` odd, `3 ≤ p`, `3 * x ≤ n` and
  `1 ≤ t`.

`n > 20000` outside the criteria and the
full H1 are untouched.  Definitions are
standard.

Verification: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0
(2m36s; checker-output-51.txt in the loop
workspace), no `sorry`/`admit`/
`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound]
for finite_range, criterion_one,
criterion_three, necessary_of_witness and
H1_subcase, [propext] for table_check,
[propext, Quot.sound] for cov1.  One
unused-variable linter warning.
`maxRecDepth` raised and `decide +kernel`
checks disclosed.  Compile: first run
failed on proof-script errors only
(trial-division bounds, decide recursion
depth, pattern nesting), fixed, no
statement change.  One Lean file, no
claim.json.
Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, points
14, lease prefix d46a0a12, PLAN note
#3003609, result note #3003899);
handoffs/reviews not read or used;
independent work.  Nothing submitted
upstream (no fork blocker).

Scouting disclosure: eight fresh
sequential step-deal batches a–h (cap ~8
set before scouting; 8 deals each;
statement-lines only; JSONDecodeError
d0/e5/e6/f0; lease IDs saved immediately
to leases51.log; all 60 scout releases
ok=True; oeis-a092938 not re-leased; no
proof/PR/handoff bodies read).  Assessed
not taken: open/research/definition-
opaque batch candidates, incl.
oeis-a007053.R1.H1 (π(2^n) non-square,
certificates heavy), oeis-a351832.R1.H2
(sixth-power representation, 185 of 2500
cases to 20000 had no witness with
x,y ≤ 20 in bounded search),
oeis-a103784.R1.H2 and oeis-a339991.R1.H1
(definition-opaque).
