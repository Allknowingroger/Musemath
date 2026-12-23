# mo-461569.R2.H1.R1.H1 — subcases (explicitly non-progress)

Stated H1: for `125167 < m`, `2 ≤ P`,
`2 ≤ Q`, `(3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16`.
Bounded audit: factorisation
`(3m-4)(3m+4) = 10^P + 10^Q` gives strong
constraints (and settles `P = Q` below), but
for `P ≠ Q` the odd part `1 + 10^|P-Q|`
splits between two factors differing by `8`,
and no elementary full proof was found.
This entry proves honestly non-progress
subcases:

* `P = Q` is impossible for every `m ≥ 2`:
  writing `m = 2s`, `(3s-2)(3s+2) =
  2^(P-1) * 5^P`, and `5^P` divides one
  factor entirely (the factors' gcd divides
  `4`), contradicting the factors differing
  by `4` since `5^P > 2^(P-1) + 4`;
* necessary conditions on any solution of
  `(3m)^2 = 10^P + 10^Q + 16` with
  `2 ≤ P, Q`: `m` is even; `P, Q` are not
  both even (mod `11`, where the right side
  would be `≡ 7`, a non-square); and
  `m % 1000 ∈ {168, 182, 318, 332, 668,
  682, 818, 832}` (mod `1000`, according
  as `min P Q = 2` or `≥ 3`);
* the conclusion for every
  `125167 < m ≤ 150000`, by a 200-entry
  candidate table (the `m` in range whose
  residue mod `1000` survives) in ten
  chunks, kernel-checked validity (all
  `P, Q ≤ 11`, the only possible exponents
  at this size) and coverage.

`m > 150000` with `P ≠ Q` and the full H1
are untouched.  Definitions are standard.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (49s;
checker-output-50.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`, `#print
axioms` [propext, Classical.choice, Quot.sound]
for even_of_eq, ne_of_eq_pow, not_both_even,
residue_of_eq, finite_range and H1_subcase,
[propext] for table1_check, none for
table1_cov.  `maxRecDepth` raised and
`decide +kernel` checks disclosed.
Compile: first runs failed on proof-script
errors only (parity/modular rewrite forms),
fixed, no statement change.  One Lean file,
no claim.json.
Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, points
5, lease prefix ca642173, PLAN note
#3003146, result note #3003287); handoffs/
reviews not read or used; independent work.
Nothing submitted upstream (no fork blocker).

Scouting disclosure: eight fresh sequential
step-deal batches a–h (cap ~8 set before
scouting; 8 deals each; statement-lines
only; JSONDecodeError b1/c5/g5; lease IDs
saved immediately to leases50.log; all
61 scout releases ok=True; oeis-a092938 not
re-leased; no proof/PR/handoff bodies
read).  Assessed not taken: open/research/
definition-opaque batch candidates, incl.
Oppermann.oppermann_conjecture.R1.H2.R1.H2
and oeis-a074766.R1.H2 (prime lower bound,
similar to entry 237), oeis-a141116.R1.H2
(prime digit length, certificates heavy),
Erdos699.erdos_699.R2.H2.R1.H4.
