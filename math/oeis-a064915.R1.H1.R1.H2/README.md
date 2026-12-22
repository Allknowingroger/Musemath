# oeis-a064915.R1.H1.R1.H2 — subcases (explicitly non-progress)

Stated H2 (statement lines only, as dealt by the desk):
for odd `n` with `1410 < n`, there exist primes
`p q : ℕ` with `n = p + q * 2 ^ 2`.

`A064915Subcase.lean` proves honestly **non-progress**
subcases:

* the conclusion for every odd `n` with
  `1410 < n ≤ 20000`, by a 9295-entry witness table
  `(n, q)` in ten chunks, kernel-checked
  (`decide +kernel`): `q` and `n - 4 * q` are prime
  by own trial-division test by all `d` with
  `2 ≤ d ≤ 141` (soundness proved for values
  `≤ 20000`); every witness has `q ≤ 163`. Coverage
  is checked by equality of the table's first
  components with the odd numbers in each chunk range;
* infinite families with fixed prime `p = 3` and
  `p = 5`: `n = 3 + 4 * q` resp. `n = 5 + 4 * q`
  for prime `q ≥ 352` (so `n > 1410`);
* elementary criteria: `n - 8`, `n - 12` or `n - 20`
  prime each give the conclusion for `n > 1410`
  (witnesses `q = 2, 3, 5`);
* necessary conditions on any witness for odd `n`:
  `p` is odd, `p ≠ 2`, `4 * q < n`, and
  `n % 4 = p % 4`.

Odd `n > 20000` outside the families/criteria and
the full H2 are untouched. Definitions are standard
(`Nat.Prime`); no custom definitions besides H2
itself. Trial-division machinery adapted from my
own earlier entries oeis-a224363.R1.H2 and
oeis-a264904.R1.H2.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (5m10s;
checker-output-40.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, family_three, family_five,
of_sub_eight_prime, of_sub_twelve_prime,
of_sub_twenty_prime and H2_subcase,
[propext, Quot.sound] for necessary_of_witness,
none for table1_check and table1_cov. `maxRecDepth`
raised for the table checks, disclosed in the file;
three unused-variable linter warnings. One Lean
file, no claim.json. Crowding unverified (desk
metadata carries no open-PR count; othersWorking 0,
lease prefix b3ad27d4, PLAN note #2997602, result
note and working-lease release recorded in the loop
workspace); handoffs/reviews not read or used;
independent work. Nothing submitted upstream
(no fork blocker).

Scouting disclosure: stored iteration-39 metadata
assessed first (this problem was the noted viable
fallback, not leased then), then eight fresh
sequential step-deal batches a–h (cap ~8 set before
scouting; 8 deals each, statement lines only,
programmatically filtered; desk flaky with many
main_index_unavailable errors and JSONDecodeError
deals a0, f1, g5; lease IDs saved to leases40.log
immediately on each deal; all scout releases
ok=True; oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read). Assessed
not taken: batch a–h candidates (open/research-level
or definition-opaque, e.g. entropy-influence,
factoring-in-P, ternary Goldbach step, Green14,
kissing number, Poincaré smooth dimension four;
Goldbach-like representation steps oeis-a230254.R1.H2.R1.H2
and oeis-a059965.R1.H2.R1.H2 noted). Compile: first
`lake` invocation failed with lake not on PATH
(no Lean run), rerun with elan PATH passed first
time; no statement change.
