# mo-514613.R3.H1 — FULL proof

For every `n` with `4 ≤ n ≤ 100`, the determinant over `ZMod 65521` of the
prime-distance Toeplitz matrix (`1` if `|i - j|` is prime, else `0`) is
nonzero.

Certificate inverse matrices for each `n = 4..100`, rows encoded as single
Nats in base 8388608; a kernel checker verifies entries `< 65521` and that
`A * B` reduces digitwise mod 65521 to the identity, and a proved soundness
lemma gives `A * B = 1`, hence `det A ≠ 0`.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound]. Crowding unverified; independently written;
handoffs/reviews not read or used.
