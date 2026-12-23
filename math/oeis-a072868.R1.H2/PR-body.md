# oeis-a072868.R1.H2 — subcases (explicitly non-progress)

Stated H2: even `k >= 1`, not a power of two,
`sigma 1 (sigma 1 k - k) != k`.

Explicitly non-progress subcases (fallback
after a bounded genuine-solve attempt):
conclusion for even `k <= 4000` not a power of
two by a 2000-entry certificate table
(kernel-checked validity and coverage), plus
abundant criterion, necessary conditions and
sharpness at `k = 4, 8`. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
