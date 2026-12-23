# mo-273976.R1.H1 — subcases (explicitly non-progress)

Stated H1: for primes `p, q`,
`(2 ^ p - 1).factorization q ≤ 2`.

User steer 2026-12-23 10:59 GMT,
verbatim "Try harder to genuinely solve
the problem", superseded the easy-problem
steer.  Eight scout batches searched for a
genuinely tractable full, disproof or
structural target.  Counterexample search
found none for prime `q ≤ 5,000,000`;
structural fact proved: odd prime
`q ∣ 2 ^ p - 1`, `p` prime, forces
`p ∣ q - 1`.  No elementary full proof
found; fallback honestly labelled
non-progress, taken on its dealt lease.

Explicitly non-progress subcases:
conclusion for prime `q ≤ 5000`, all
primes `p`, by a 5001-entry certificate
table (twenty-one chunks of at most 250,
kernel-checked validity and coverage;
factorisation of `q - 1`, powmod check
mod `q ^ 3`), plus criterion and
necessary conditions. Full H1 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
