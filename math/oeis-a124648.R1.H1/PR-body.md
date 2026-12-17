Math result: oeis-a124648.R1.H1 (subcases, explicitly non-progress)

Sorry-free Lean (standard axioms [propext, Classical.choice,
Quot.sound], kernel decide, no native_decide): exact cards
(bases 0).card = 10 and (bases 1).card = 16 for n in
[100^k, 100^(k+1)) with n^i zeroless (i=1..6); three explicit
elements of bases 2; hence 2*(bases k).card < 2^k fails for
k = 0, 1, 2 and any threshold K in H1 satisfies K ≥ 3.

Existence of K untouched; explicitly non-progress. Crowding
unverified (no open-PR count in desk metadata); handoffs not read
or used; independently written. Nothing submitted upstream.

Disclosure: subset `decide` over `bases 2` ran out of memory
(evaluates a 990k filter); replaced by per-witness membership
proofs. Narrow imports (`Mathlib.Tactic`). First scout curl
returned non-JSON (parse error, nothing printed); retry leased
directly. Offline lease.

Prepared only — not submitted upstream.
