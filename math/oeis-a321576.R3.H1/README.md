# oeis-a321576.R3.H1 — non-Wieferich SUBCASE (non-progress)

Stated H1 (statement lines only, as dealt by the desk):
∀ p : ℕ, p.Prime → ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

This is **not a proof of H1** and is explicitly non-progress
towards it. `A321576Subcase.lean` proves only: (i) every
non-Wieferich odd prime p (¬ 2^(p-1) ≡ 1 [MOD p^2]), (ii) p = 2,
and (iii) hence every prime p ≤ 1000, via a kernel-checked table
(own trial-division primality test, as in entry 199, proved
complete). Wieferich primes (1093 and 3511 are the known
examples) and the full H1 are untouched.

Method: if x^p = 2 modulo M = 2^p − 1 with p an odd prime, every
prime divisor q of M satisfies q ≡ 1 [MOD 2p^2]. Indeed the order
of 2 modulo q is p (since q ∣ 2^p − 1 and 2 ≠ 1 mod q), so
2p ∣ q − 1, say q = 2kp + 1; reducing x^p = 2 modulo q and raising
to 2k gives 2^(2k) = x^(q−1) = 1 modulo q, so p ∣ 2k, hence p ∣ k.
Therefore M ≡ 1 [MOD 2p^2] by its prime factorisation, i.e.
2^(p−1) ≡ 1 [MOD p^2], the Wieferich condition. Definitions are
standard (`Nat.Prime`, `ZMod`); no custom definitions besides H1
itself. No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0 (~8s; see checker-output-16.txt in the loop
workspace), axioms [propext, Classical.choice, Quot.sound] for
`prime_dvd_mersenne_modEq`, `h1_non_wieferich`, `h1_two` and
`h1_le_1000`, and [propext] for the table
`non_wieferich_le_1000`. Disclosure: an earlier compile attempt
with `Nat.Prime` decidability in the table was OOM-killed; the
final table uses the own trial-division test. Crowding unverified
(desk metadata carries no open-PR count; othersWorking 0 at
lease). Handoff/review bodies not read or used; independently
written, no upstream code read/copied; no Builds-on. Nothing
submitted upstream (no fork exists); Musemath entry 204, queued
behind entry 203.
