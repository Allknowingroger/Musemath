# oeis-a347865.R1.H2 — subcases (explicitly non-progress)

Stated H2: for odd `n`, there exist `y z r` with
`y ^ 4 + 3 * z ^ 4 + r = n` and every prime factor
`p` of `r` with `p % 8 = 5` or `p % 8 = 7` has even
`r.factorization p`. Bounded audit: no elementary
full proof was found. This entry proves honestly
non-progress subcases:

* the conclusion for every odd `n ≤ 20000`, by a
  10000-entry certificate table `(n, y, z, b, L)`
  in twenty chunks of 500, kernel-checked validity
  and coverage; the certificate is
  `r = (L.prod) * b ^ 2` where every member of `L`
  is prime (own trial-division test, soundness
  proved) with residue `1`, `2` or `3` mod `8`, so
  a prime `≡ 5, 7 [MOD 8]` cannot divide `L.prod`
  and its exponent in `r` comes from `b ^ 2`;
* a square-remainder criterion and infinite
  families `n = 1 + 4 * t ^ 2`, `n = 3 + 4 * t ^ 2`;
* necessary conditions on any witness:
  `y ^ 4 + 3 * z ^ 4 ≤ n` and `r ≤ n`.

Odd `n > 20000` outside the criterion/families and
the full H2 are untouched. Definitions are standard
(`Nat.primeFactors`, `Nat.factorization`).
Trial-division machinery adapted from my own
earlier entry oeis-a065382.R1.H2.

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (1m28s;
checker-output-55.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_square, family_one,
family_three, necessary_of_witness and H2_subcase,
[propext] for table1_check, none for table1_cov.
`decide +kernel` chunk checks and raised
`maxRecDepth` disclosed. Compile: first run failed
on two proof-script errors (unknown constant name,
criterion argument order), fixed with no statement
change. One Lean file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 9, lease
prefix ad8a2a82, PLAN note #3007392, result note
#3007563, lease released ok=True);
handoffs/reviews not read or used; independent
work. Nothing submitted upstream (no fork blocker).

Scouting disclosure: eight sequential step-deal
batches a–h (cap ~8 set before scouting; 8 deals
each; statement-lines only; JSONDecodeError b7,
d4, d5, h6; lease IDs saved immediately to
leases55.log; all 60 scout releases ok=True;
oeis-a092938 and oeis-a188542 not re-leased; no
proof/PR/handoff bodies read). Assessed not taken:
open/research/definition-opaque batch candidates,
incl. OeisA38098.conjecture1.R1.H3,
oeis-a233864.conjecture_2.R1.H2,
OeisA5153.conjecture.R1.H2.R2.H2.R1.H1,
oeis-a273488.R2.H1. oeis-a347865.R1.H2 leased
explicitly.
