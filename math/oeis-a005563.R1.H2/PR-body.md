# oeis-a005563.R1.H2 — subcases (explicitly non-progress)

Stated H2 (Brocard): `8 ≤ k` implies
`n ^ 2 ≠ k.factorial + 1` for all `n`.

Explicitly non-progress subcases:
conclusion for `8 ≤ k ≤ 500` by a
493-entry modulus-certificate table
(two chunks of at most 250,
kernel-checked validity and coverage;
own factorial-mod checker, soundness
proved), plus modulus criterion,
necessary conditions and sharpness
examples `k = 4, 5, 7`. Full H2
untouched.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent
work, handoffs not read or used; nothing
submitted upstream.
