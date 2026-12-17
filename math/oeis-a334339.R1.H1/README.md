# oeis-a334339.R1.H1 — full proof of H1

Step H1: ∀ n : ℕ, n ≤ 1000 → 0 < n → ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ,
ArithmeticFunction.sigma 1 (m * n) = c ^ 3.

This evidence proves H1 **in full** (not a subcase).  `A334339H1.lean`
contains an explicit certificate table for n = 1, …, 1000: each entry
gives m, c, and the prime factorisation of m * n.  A Boolean checker
verifies every entry (m > 0; factorisation multiplies to m * n; product
of geometric sums 1 + p + … + p ^ e equals c ^ 3; every listed base is
prime by an own trial-division test proved sound in the file, with
positive exponent; listed primes distinct), and a proved soundness
lemma (multiplicativity of sigma 1 over coprime prime powers) turns a
passing entry into the required witness.  Table check and coverage
check are kernel `decide`; no `native_decide` (the word appears only
in a comment).

Witness search (not part of the proof): m is a product of prime-power
blocks p ^ e with p ∤ n, chosen by meet-in-the-middle matching of
cubefree parts of sigma 1 n against block factors sigma 1 (p ^ e);
the last two cases (n = 673, 729) needed blocks whose sigma factor is
divisible by 337 resp. 1093.  Largest m is 233551160449 (n = 733);
largest listed prime is 32789.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms A334339H1.h1` = [propext, Classical.choice, Quot.sound]
(table_check: [propext] only).  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease).  Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); queued as Musemath
entry 198.
