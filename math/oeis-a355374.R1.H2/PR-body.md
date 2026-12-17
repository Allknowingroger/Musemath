# Math result: oeis-a355374.R1.H2 (subcases, explicitly non-progress)

Digit-sum partition π(4^k) = Σ_{j=1}^{2k+1} #{primes p ≤ 4^k :
binary digit sum = j}; pigeonhole class satisfying the H2-shaped
inequality (not necessarily j = k); maximality sufficient condition;
exact counts (π, digit) = (0,0), (2,1), (6,2), (18,6), (54,13) for
k = 0..4, so H2's inequality holds for k ≤ 4.  Eventual K untouched;
no progress claimed.

Sorry-free Lean (standard axioms only), independently written.
Crowding unverified; handoffs not read or used.  Musemath entry 197
queued behind 175–196; nothing submitted upstream.

Disclosure: `k = 5` `decide` exceeded the heartbeat limit in a
preliminary test (external values pi=172/digit=48 not claimed in
Lean); the final file stops at `k = 4`. Imports `Mathlib.Tactic` +
`Mathlib.Data.Nat.Digits.Lemmas`.

Prepared only — not submitted upstream.
