# Math result: oeis-a250201.R1.H1 (full proof of H1)

H1: ∀ n, 2 ≤ n ≤ 100 → ∃ b ≥ 2, Prime (homCyclotomic n b (b - 1)),
with `homCyclotomic n x y = Phi_n(x, y)` per the problem title.
Proved in full by an explicit certificate table (n = 2..100: witness
b, prime value p = Φ_n(b, b-1), Pratt/Lucas primality certificate
nodes for p) checked by kernel `decide` in chunks, with proved
soundness (own binary modular exponentiation; Mathlib
`lucas_primality`).  Definition disclosure: upstream definition not
read (statement/title lines only); `homCyclotomic` is defined in the
standard way via `x^k - y^k = ∏_{d ∣ k} Φ_d(x, y)`.  No
`native_decide`, sorry-free, standard axioms only
[propext, Classical.choice, Quot.sound].

Independently written.  Crowding unverified (othersWorking 0 at
lease; desk metadata has no open-PR count); handoffs/reviews not
read or used.  Musemath entry 200; nothing submitted upstream
(no fork exists — a verified full proof would go upstream per
policy once a submission route exists).
