# oeis-a230121.R1.H2 — non-progress subcases

Stated H2: for every `n` with `n % 5 = 2`
and `12 < n`, there are `x y z t` with
`0 < x`, `x ≤ y`, `y ≤ z`, `x + y + z = n`
and
`x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2`
(natural division).

Proved here, explicitly **non-progress**
(genuine-solve steer; see below): the
conclusion for `n = 5*m + 2` with
`3 ≤ m ≤ 402` (so `n ≤ 2012`), by a
400-entry witness table `(i,x,y,z,t)` in
chunks of 250 and 150, kernel-checked
validity and coverage; a division-free
criterion; and necessary bounds
`3x ≤ n`, `n ≤ 3z`, `z < n`, `z ≤ t`,
`t(t+1) ≤ 3z(z+1)` on any witness. The
full H2 is untouched.

Genuine attempt: eight sequential scout
batches a–h (cap ~8). Structural
candidates analysed/searched, released
with notes, no claim:
oeis-a398769.R1.H2.R2.H3 (digit list;
`k ≡ total [MOD 81]`, valuation
differences at 3, 5, 7 never all
non-positive in search over lengths
≤ 11, but arbitrary-list valuation
formalisation resisted bounded effort);
Erdos873.erdos_873.R2.H2 (divisors in
`[u, u+u/R]`, `L ≤ R^d`; no divisor
divides another and pairwise lcm bounds
do not bound the count elementarily);
oeis-a298299.R1.H2 (prime-divisor
construction; `b` found for many
`n ≤ 30`, none `b < 600` for
`n = 21, 27, 30`; cyclotomic order
argument leaves exceptional primes).
For this problem, linear families with
`x,y,z,t` proportional to `(1,2,2,3)/5`
cover other residue classes mod 5, but a
search over denominators up to 100 found
no linear family for `n ≡ 2 [MOD 5]`.
The rest definition-opaque or
research/open.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (12s final,
checker-output-140.txt in loop workspace),
no `sorry`/`admit`/`native_decide` (words
in comment only), no linter warnings,
raised `maxRecDepth` and `decide +kernel`
disclosed. Axioms: finite_range and
h2_subcase [propext, Quot.sound];
criterion and necessary_of_witness
[propext, Classical.choice, Quot.sound];
table1_check and table1_cov none.
Compile: first runs proof-script errors
only (range' membership form, allEntries
unfolding, deprecated push_neg), fixed,
no statement change.

Crowding unverified (no open-PR count in
desk metadata; othersWorking 0, points
14). Independent work;
handoffs/reviews/proof/PR bodies not read
or used, nothing inadvertently seen.
Nothing submitted upstream (no fork;
entry 328 queued behind 327 in Musemath).
