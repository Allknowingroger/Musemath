# oeis-a230121.R1.H1 — subcases (explicitly non-progress)

Stated H1 (statement lines only, as dealt by the desk):
for `n % 5 = 0` and `5 < n`, there exist `x y z t : ℕ`
with `0 < x`, `x ≤ y`, `y ≤ z`, `x + y + z = n` and
`x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2`.

`A230121Subcase.lean` proves honestly **non-progress**
subcases:

* the conclusion for every `n % 5 = 0` with
  `5 < n ≤ 20000`, by a 3999-entry witness table
  `(n, x, y, t)` with `z = n - x - y`, in ten chunks,
  kernel-checked (`decide +kernel`) validity and
  coverage; every witness has `x ≤ 28`;
* a criterion: if `0 < x ≤ y`, `y ≤ n - x - y` and
  `x*(x+3) + y*(y+3) = 2*n + 2`, the conclusion holds
  with `z = n - x - y`, `t = z + 1`;
* necessary conditions on any witness: `z < t` and
  `(2*t+1)^2 = (2*x+1)^2 + (2*y+1)^2 + (2*z+1)^2 - 2`
  over the integers.

`n > 20000` outside the criterion and the full H1 are
untouched. Definitions are standard; no custom
definitions besides H1 itself.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` from Musemath exit 0 (44s;
checker-output-41.txt in the loop workspace), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
finite_range, criterion, necessary_of_witness and
H1_subcase, none for table1_check and table1_cov.
`maxRecDepth` raised for the table checks, disclosed
in the file; one unused-variable linter warning.
First compile failed on Even/divisibility coercion
and a criterion nlinarith step; fixed, no statement
change. One Lean file, no claim.json. Crowding
unverified (desk metadata carries no open-PR count;
othersWorking 0, lease prefix b8f3ed56, PLAN note
#2997936, result note and working-lease release
recorded in the loop workspace); handoffs/reviews
not read or used; independent work. Nothing
submitted upstream (no fork blocker).

Scouting disclosure: eight fresh sequential
step-deal batches a–h (cap ~8 set before scouting;
8 deals each, statement lines only, programmatically
filtered; desk flaky with many
main_index_unavailable errors and JSONDecodeError
deals d2, d3; lease IDs saved to leases41.log
immediately on each deal; all scout releases
ok=True; oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read). Stored
Goldbach-like candidates oeis-a230254.R1.H2.R1.H2
and oeis-a059965.R1.H2.R1.H2 were passed over for
variety. Assessed not taken: batch a–h candidates
(open/research-level or definition-opaque, e.g.
Collatz step, Green68, P=BPP, weak BSD, curling
number, Grimm weak).
