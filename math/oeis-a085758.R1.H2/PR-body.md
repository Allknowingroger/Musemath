# oeis-a085758.R1.H2 — non-progress subcases

Stated H2: every `x > 0` divisible by `1764`
has a totient duplicate `y ≠ x` with
`totient y = totient x = 2 * m`.

Proved here, explicitly non-progress: the
conclusion whenever `¬ 43^2 ∣ x`, via
`y = 43 * x / 42` or `y = 42 * x / 43`; also
under `27 ∣ x` whenever `¬ 127^2 ∣ x`, via the
`127`/`126` transformation; plus necessary
witness conditions. The case `43^2 ∣ x`
without extra hypotheses and the full H2 are
untouched.
Genuine attempt: eight scout batches; sigma
mod n, Erdos 699 residue step, `10^(2^k)+1`,
Rule 30, prime-power counting and
`3 * totient k = k + 1` candidates
analysed/searched, no full proof.

Lean/Mathlib v4.33.1, exit 0, no
`sorry`/`admit`/`native_decide`, standard
axioms. Crowding unverified; independent work,
handoffs not read or used; nothing submitted
upstream.
