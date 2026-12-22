# Erdos11.erdos_11.variants.not_four_dvd.R1.H1 — subcases (explicitly non-progress)

Stated H1: for odd `n` with `1 < n`, there exist
`k l : ℕ` with `Squarefree k` and `n = k + 2 ^ l`.
Bounded audit found no elementary full proof.
This entry proves honestly non-progress subcases:

* the conclusion for every odd `1 < n ≤ 20000`, by a
  9999-entry witness table `(n, l)` in ten chunks,
  kernel-checked validity and coverage; every
  witness has `l ≤ 5`, and squarefreeness of
  `k = n - 2^l` is certified by checking no prime
  square `p * p` (`p ≤ 139`) divides `k`;
* criteria: if `n - 2`, `n - 4` or `n - 8` is
  squarefree (and positive), the conclusion holds;
* an infinite family: `n = p + 2 ^ l` with `p`
  prime gives the conclusion;
* necessary conditions on any witness for odd `n`:
  `k < n`, and `l = 0` or `k` is odd.

Odd `n > 20000` outside the criteria/family and
the full H1 are untouched.  Definitions are
standard; no custom definitions besides H1 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (1m18s; checker-output-42.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, necessary_of_witness and H1_subcase,
[propext, Quot.sound] for criterion, [propext] for
family and table1_check, none for table1_cov.
`maxRecDepth` raised and `decide +kernel` table
checks disclosed in the file.  Compile redesigns:
first checker (all `d*d`, `2 ≤ d ≤ 141`) compile
was interrupted by a runtime restart after ~4min
with no output; replaced by prime-square checker;
then proof-script omega errors only, fixed, no
statement change.  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no
open-PR count; othersWorking 0, points 25, lease
prefix dfa375ad, PLAN note #2998433, result note
and working-lease release recorded in the loop
workspace); handoffs/reviews not read or used;
independent work.  Nothing submitted upstream
(no fork blocker).

Scouting disclosure: eight fresh sequential
step-deal batches a–h (cap ~8 set before scouting;
8 deals each, statement lines only, programmatically
filtered; JSONDecodeError deal d2; lease IDs saved
to leases42.log immediately on each deal; all scout
releases ok=True; oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read).  Assessed
not taken: batch a–h candidates (open/research-level
or definition-opaque, e.g. weak BSD, Schanuel,
density hypothesis, Hajós, Smale central
configurations; finite-range candidates
oeis-a266231.R1.H2, oeis-a154800.R1.H2.R1.H3,
oeis-a191858.R1.H2.R1.H2, oeis-a151819.R1.H2 noted).
