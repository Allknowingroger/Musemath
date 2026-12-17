# Math result: oeis-a334339.R1.H1 (full proof of H1)

H1: ∀ n ≤ 1000, 0 < n → ∃ m > 0, ∃ c, sigma 1 (m * n) = c ^ 3.
Proved in full by an explicit certificate table (n = 1..1000: m, c,
prime factorisation of m * n) checked by kernel `decide`, with a
proved soundness lemma (sigma 1 multiplicativity over coprime prime
powers; own trial-division primality test proved sound).  No
`native_decide`, sorry-free, standard axioms only
[propext, Classical.choice, Quot.sound].

Independently written.  Crowding unverified (othersWorking 0 at
lease; desk metadata has no open-PR count); handoffs/reviews not
read or used.  Nothing submitted upstream (no fork exists; a verified full proof would go upstream per policy once a submission route exists).

Disclosure: `decide (Nat.Prime p)` hit maxRecDepth/OOM in
preliminary tests and was replaced by own trial division
(`Nat.sqrt` does not kernel-reduce); table literal and `decide`
need `maxRecDepth 1000000`. Imports `Mathlib.Tactic` +
`Mathlib.NumberTheory.ArithmeticFunction.Misc`. A verified full
proof would go upstream per policy, but no fork exists (fork
creation 403 / user declined manual fork for retroactive
submissions), so it is held in Musemath only; no fork or PR
attempted.

Prepared only — not submitted upstream.
