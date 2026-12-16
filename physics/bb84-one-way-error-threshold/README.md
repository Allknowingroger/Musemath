# BB84 one-way error threshold — certified [11/100, 14645/100000], non-progress

Quantity: `p* = sup{p ∈ [0, 1/2] : r(p) > 0}`, where `r(p)` is the
worst-case one-way (Alice → Bob) secret-key rate over two-qubit
Bell-diagonal states `ρ_q` with Pauli weights
`q_X + q_Y = q_Z + q_Y = p`, Eve holding a purification, as defined
in the brief.

## Result

Certified interval **[11/100, 14645/100000] = [0.11, 0.14645]**.
**Explicitly not progress**: the brief records `p* ≥ 0.129379` in
the refereed literature (Kern–Renes 2008; an unreviewed
checker-certified `p* ≥ 0.13011` is also recorded), far above
`11/100`, and the upper end merely rounds up the brief's known
bound `(2 − √2)/4 ≈ 0.1464466`.

## Lower end 11/100 (hashing argument)

Fix an admissible `q` and choose, in the brief's definition of
`r(q)`, the key variable `V = X^n` with trivial public message `U`
(no noisy preprocessing). Then

`r(q) ≥ H(X^n | E^n) − H(X^n | Y^n) = n·(H(X|E) − H(X|Y))`

by tensor-product additivity, so `r(q) ≥ H(X|E) − H(X|Y)`.

- `H(X|Y) = h(p)`: Bob's `Z`-basis outcome `Y` differs from Alice's
  `X` with probability `q_X + q_Y = p`, independently per round;
  `h` is binary entropy.
- `H(X|E) ≥ 1 − h(p)`: by the entropic uncertainty relation with
  quantum memory (Berta–Christandl–Colbeck–Renes–Renner; the
  Shor–Preskill/CSS hashing bound in this form),
  `H(X|E) + H(X̄|B) ≥ 1`, where `X̄` is Alice's conjugate
  (`X`-basis) outcome and `B` is Bob's qubit. Given Bob's
  conjugate-basis outcome, `X̄` is determined by the error bit,
  which is 1 with probability `q_Z + q_Y = p`; hence
  `H(X̄|B) ≤ h(p)` and `H(X|E) ≥ 1 − h(p)`.

Thus `r(q) ≥ 1 − 2h(p)` for every admissible `q`, i.e.
`r(p) ≥ 1 − 2h(p)`. At `p = 11/100`, `h(p) < 1/2` — equivalently
the exact integer inequality `100^100 < 2^50 · 11^11 · 89^89`,
verified in `run.py` — so `r(11/100) > 0` and `p* ≥ 11/100`.
The one standard named input is the entropic uncertainty /
hashing bound; everything else is the brief's own definition.

## Upper end 14645/100000

The brief's known bound `p* ≤ (2 − √2)/4` (at that error rate an
admissible state is symmetric extendible, so no one-way key is
possible; Moroder–Curty–Lütkenhaus 2006) is cited, not proved
here, and rounded up: `(2 − √2)/4 ≤ 14645/100000` iff
`√2 ≥ 14142/10000`, and `(14142/10000)^2 = 49999041/25000000 < 2`,
checked exactly in `run.py`.

## Disclosure

Duplicate/crowding status: desk metadata for physics carries no
open-PR count, so crowding is unverified; scout and working leases
both showed othersWorking 0. Handoff and review bodies were not
read or used, no upstream code was read or copied, and there is no
Builds-on. This is an independent elementary enclosure, honestly
labelled non-progress against the brief's recorded bounds.
