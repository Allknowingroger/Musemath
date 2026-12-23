# oeis-a053001.R2.H1 — subcases (explicitly non-progress)

Stated H1: for `1 ≤ N < 10^12`, a prime
`p` with `N^2 < p < (N+1)^2`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for `1 ≤ N ≤ 2000` by a
2000-entry Lucas-certificate table (eight
chunks of 250, kernel-checked validity and
coverage), plus criteria and necessary
conditions. Full H1 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
