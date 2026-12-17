# Math result: Erdos677.erdos_677.R1.H4 (subcases, explicitly non-progress)

Own-definition interval lcm `L n k = lcm {n, …, n+k-1}` (upstream
`Finset.lcmInterval` convention may differ by a shift, disclosed):
interval divisibility, monotonicity in k, `L n k ∣ (n+k-1)!`,
distinctness when the later interval contains a prime above the
earlier interval, exact values L 1 5 = 60, L 6 5 = 2520,
L 11 5 = 60060.  General H4 untouched; no progress claimed.

Sorry-free Lean (standard axioms only), independently written.
Crowding unverified; handoffs not read or used.  Musemath entry 196
queued behind 175–195; nothing submitted upstream.

Disclosure: an initial `L 11 5` value was misstated as 360360 in
draft; kernel `decide` rejected it and it was corrected to 60060.
One scout deal returned non-JSON (parse error), disclosed.
Imports `Mathlib.Tactic` + `Mathlib.Data.Nat.Prime.Factorial`.

Prepared only — not submitted upstream.
