# oeis-a321610.R1.H1 — subcases (explicitly non-progress)

Stated H1: for `9 ≤ n`, there is a permutation
`f` of `Fin (n / 2)` such that for every `i`,
`(2*i+1+2*(n%2))^2 + (2*(f i)+2)^2` is prime
(a perfect matching in the bipartite graph
joining odd `a` to even `b` when `a^2+b^2` is
prime).  Bounded audit found no elementary
full proof.  This entry proves honestly
non-progress subcases:

* the conclusion for every `9 ≤ n ≤ 200`, by a
  192-entry matching table `(n, f)` in ten
  chunks, kernel-checked validity (permutation
  and primality) and coverage; primality is
  certified by own trial division by all primes
  `≤ 283` (soundness proved);
* criteria: the identity permutation, or the
  reversal permutation, whenever all its values
  are prime;
* necessary conditions on any witness value:
  it is `≡ 1 [MOD 4]` and at least `5`.

`n > 200` outside the criteria and the full H1
are untouched.  Definitions are standard
(`Nat.Prime`, `Equiv.Perm`).

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (4m06s;
checker-output-46.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice,
Quot.sound] for finite_range,
necessary_of_witness and H1_subcase,
[propext, Quot.sound] for criterion_id and
criterion_rev, [propext] for table1_check,
none for table1_cov.  `maxRecDepth` raised
and `decide +kernel` table checks disclosed.
Compile: first two runs failed only on
proof-script errors (positivity goal form,
unknown `pow_le_pow_left`, mod-rewrite form,
`b*b` vs `b^2`); fixed, tested standalone
where useful, no statement change.  One Lean
file, no claim.json.  Crowding unverified
(desk metadata carries no open-PR count;
othersWorking 0, points 14, lease prefix
4fdd7f87, PLAN note #3000611, result note
#3001129, working lease released ok=True);
handoffs/reviews not read or used; independent
work.  Nothing submitted upstream (no fork
blocker).

Scouting disclosure: stored candidates
assessed first from stored metadata
(oeis-a266231.R1.H2 witnesses sparse/large —
128 of the eligible `n ≤ 20000` had no witness
with `y,z ≤ 300`; oeis-a191858.R1.H2.R1.H2
Oppermann-type; oeis-a230254.R1.H2.R1.H2
Goldbach-like), then eight fresh sequential
step-deal batches a–h (cap ~8 set before
scouting; 8 deals each; statement lines only,
programmatically filtered; JSONDecodeError
deals a0, e6, g1, g2; lease IDs saved to
leases46.log immediately; all scout releases
ok=True; oeis-a092938 not re-leased; no
proof/PR/reduction/handoff bodies read).
Assessed not taken: batch candidates
(open/research-level or definition-opaque,
e.g. ERH, Hilbert problems, Jacobian-type
steps; oeis-a351458.R1.H2 sigma step and
oeis-a081237.R1.H1 moebius step noted).
