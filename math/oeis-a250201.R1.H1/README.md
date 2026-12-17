# oeis-a250201.R1.H1 — full proof of H1

Step H1: ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ∃ b : ℕ, 2 ≤ b ∧
Prime (homCyclotomic n b (b - 1)), where the problem title identifies
`homCyclotomic n x y` as `Phi_n(x, y)`, the homogeneous cyclotomic value.

This evidence proves H1 **in full** (not a subcase): for every
n = 2, …, 100 there is a witness b ≥ 2 with Φ_n(b, b-1) prime.
`A250201H1.lean` contains an explicit certificate table of 99 entries
(n, b, p, nodes): p = Φ_n(b, b-1) and `nodes` is a Pratt/Lucas primality
certificate for p (nodes in increasing order; each node's factorisation
of q - 1 uses earlier certified primes, with a Lucas witness checked by
own binary modular exponentiation).  Soundness uses Mathlib's
`lucas_primality`.  Table check (in chunks) and coverage
(`table.map Prod.fst = range' 2 99`) are kernel `decide`;
no `native_decide` (the word appears only in a comment).

Definition disclosure: the upstream definition of `homCyclotomic` was
not read (statement/title lines only).  In the file it is defined in the
standard mathematical way via `x^k - y^k = ∏_{d ∣ k} Φ_d(x, y)`,
matching the problem title `Phi_n(b, b-1)`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms A250201H1.h1` = [propext, Classical.choice, Quot.sound]
(table_check: [propext, Quot.sound]).  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease).  Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); Musemath entry 200.
