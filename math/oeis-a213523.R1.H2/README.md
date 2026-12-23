# oeis-a213523.R1.H2 — subcases (explicitly non-progress)

Stated H2: for `273118 < n`, there exist integers
`x y z`, each at least `-3` with `10 ∣ x + 3` etc.,
and `40 * n + 27 = x ^ 2 + y ^ 2 + z ^ 2`. Bounded
audit: no elementary full proof was found (three
squares with congruence conditions). This entry
proves honestly non-progress subcases:

* the conclusion for every `273118 < n ≤ 293118`,
  by a 20000-entry certificate table `(n, a, b, c)`
  in forty chunks of 500, kernel-checked validity
  and coverage; the certificate is
  `5 * (a ^ 2 + b ^ 2 + c ^ 2) =
  2 * n + 3 * (a + b + c)`, equivalent to the stated
  equation for `x = 10 * a - 3` etc.;
* infinite families `n = 5 * t ^ 2 - 3 * t`
  (`t ≥ 235`) and `n = 10 * s ^ 2 - 3 * s`
  (`s ≥ 166`), both with `n > 273118`;
* an endpoint criterion (`40 * n + 9` the square
  of `10 * a - 3`) and necessary conditions
  `x ^ 2 ≤ 40 * n + 27`, `x % 10 = 7`, `Odd x`.

`n > 293118` outside the families/criterion and
the full H2 are untouched. Definitions are
standard.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (1m24s;
checker-output-56.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_endpoint, family_one,
family_two, necessary_of_witness and H2_subcase,
[propext] for table1_check, none for table1_cov.
`decide +kernel` chunk checks and raised
`maxRecDepth` disclosed; one unused-tactic linter
warning. Compile: first run failed on proof-script
errors only (positivity goals, two nlinarith
bounds), fixed with no statement change. One Lean
file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 14, lease
prefix 698ebe57, PLAN note #3008049, result note
#3008200, lease released ok=True);
handoffs/reviews not read or used; independent
work. Nothing submitted upstream (no fork blocker).

Scouting disclosure: stored leftovers assessed
first (research-level), then eight sequential
step-deal batches a–h (cap ~8 set before
scouting; 8 deals each; statement-lines only;
JSONDecodeError b1, b3, f2; lease IDs saved
immediately to leases56.log; all 61 scout
releases ok=True; oeis-a092938 and oeis-a188542
not re-leased; no proof/PR/handoff bodies read).
Assessed not taken: open/research/definition-
opaque batch candidates, incl.
Andrica.andrica_conjecture.R1.H2,
oeis-a217721.R1.H2, oeis-a000009.R3.H2,
oeis-a210642.R1.H1. oeis-a213523.R1.H2 leased
explicitly.
