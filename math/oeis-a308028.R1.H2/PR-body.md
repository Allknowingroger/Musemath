# oeis-a308028.R1.H2 — subcases (explicitly non-progress)

Stated H2: `1006 < n` gives odd primes
`p q r`, `p + q + r = 2n + 1`,
`IsSquare (2p + 4q + 6r)`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `1006 < n <= 3006` by a
2000-entry certificate table (kernel-checked
validity and coverage), plus criterion and
necessary parity conditions. Full H2
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
