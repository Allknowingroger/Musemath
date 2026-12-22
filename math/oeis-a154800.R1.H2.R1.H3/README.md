# oeis-a154800.R1.H2.R1.H3 — subcases (explicitly non-progress)

Stated H3: for `334 ≤ k` with `6 * k + 1` not
prime, there exist `a < b` with `a + b + 1 = k`
and both `6 * a + 5` and `6 * b + 5` prime.
Bounded audit found no elementary full proof
(Goldbach-like).  This entry proves honestly
non-progress subcases:

* the conclusion for every `334 ≤ k ≤ 10000`
  (without needing the `6 * k + 1` hypothesis),
  by a 9667-entry witness table `(k, a)`,
  `b = k - 1 - a`, in twenty chunks, kernel-checked
  validity and coverage; every witness has
  `a ≤ 38`, and primality is certified by own
  trial division by all primes `≤ 347`
  (soundness proved);
* criteria: `6 * k - 1`, `6 * k - 7` or
  `6 * k - 13` prime (witnesses `a = 0, 1, 2`);
* a family: `k = b + 1` with `6 * b + 5` prime
  (witness `a = 0`);
* necessary conditions on any witness:
  `(6 * a + 5) + (6 * b + 5) = 6 * k + 4` and
  `2 * a + 1 < k`.

`k > 10000` outside the criteria/family and the
full H3 are untouched.  Definitions are
standard; no custom definitions besides H3 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (4m57s; checker-output-43.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_zero, family and H3_subcase,
[propext, Quot.sound] for necessary_of_witness,
none for table1_check/table1_cov.
`maxRecDepth` raised and `decide +kernel` table
checks disclosed in the file.  Compile redesigns:
first design (`334 ≤ k ≤ 20000`, 19667 entries, ten
chunks) was OOM-killed after ~3m26s; range reduced
to `k ≤ 10000` in twenty chunks; then proof-script
errors only (omega/minFac, `le_or_lt` name), fixed,
no statement change.  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 7, lease
prefix 5bf2f47a, PLAN note #2999358, result note
and working-lease release recorded in the loop
workspace); handoffs/reviews not read or used;
independent work.  Nothing submitted upstream
(no fork blocker).

Scouting disclosure: stored iteration-42 finite-range
candidates assessed first (oeis-a266231.R1.H2,
oeis-a154800.R1.H2.R1.H3, oeis-a191858.R1.H2.R1.H2,
oeis-a151819.R1.H2), then eight fresh sequential
step-deal batches a–h (cap ~8 set before scouting;
8 deals each, statement lines only, programmatically
filtered; JSONDecodeError deals b5, c1, f3, h3, h4,
h5; lease IDs saved to leases43.log immediately on
each deal; all scout releases ok=True; oeis-a092938
not re-leased; no proof/PR/reduction/handoff bodies
read).  Assessed not taken: batch a–h candidates
(open/research-level or definition-opaque, e.g.
weak BSD, Rule 30, Hilbert–Smith, odd perfect
numbers, Collatz residues; stored oeis-a266231,
oeis-a191858, oeis-a151819 noted).
