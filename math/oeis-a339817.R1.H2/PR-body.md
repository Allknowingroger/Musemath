# oeis-a339817.R1.H2 — subcases (explicitly non-progress)

Non-progress subcases of H2 (`1 < n`, `n` not
prime, `Squarefree n`, `y * Nat.totient n ≠ n - 1`):
conclusion for `n ≤ 5000` by a 4999-entry
certificate table in twenty chunks of at most
250, kernel-checked (prime / non-squarefree /
prime-divisor-modulus tags, five Carmichael
exceptions by direct totient values); prime case;
necessary conditions. Full H2 untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard axioms.
Crowding unverified; independent work, handoffs
not read or used; nothing submitted upstream.
