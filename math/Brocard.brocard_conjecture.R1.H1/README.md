# Brocard.brocard_conjecture.R1.H1 — subcases (explicitly non-progress)

Stated H1: for every `x ≥ 2` there is a prime
`p` with `x^2 < p < x*(x+1)` (Brocard-type prime
gap). Bounded audit found no elementary full
proof. Chosen under the user's 2026-12-23
easy-problem steer (cheapest tractable, modest
scope). Honestly non-progress subcases:

* the conclusion for every `2 ≤ x ≤ 500`, by a
  499-entry witness table `(x, p)` in two chunks
  of at most 250, kernel-checked validity and
  coverage; primality by an own trial-division
  test (divisors `2..501`, soundness proved);
* criteria: `x^2+1` prime, or `x*(x+1)-1` prime;
* necessary conditions on any witness: `p` odd
  and `x < p`.

`x > 500` outside the criteria and the full H1
are untouched. Definitions are standard
(`Nat.Prime`). Trial-division machinery adapted
from my own earlier entries.

Verification: Lean/Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (53s, checker-output-63.txt
in the loop workspace), no `sorry`/`admit`/
`native_decide`, `maxHeartbeats`/`maxRecDepth`
raised and `decide +kernel` disclosed. Axioms
[propext, Classical.choice, Quot.sound] for
finite_range, criterion_succ, criterion_pred,
necessary_of_witness and H1_subcase; [propext]
table1_check; none table1_cov. Compile: first
design (`x ≤ 1000`, pairwise-by-decide) hit
heartbeat timeouts; bound reduced to 500 with an
inductive pairwise lemma and proof-script fixes,
no statement change.

Crowding unverified (no open-PR count in desk
metadata; othersWorking 0). Independent work;
handoffs/reviews/proof/PR bodies not read or used.
Nothing submitted upstream (no fork); queued in
Musemath as entry 251 behind 250.
