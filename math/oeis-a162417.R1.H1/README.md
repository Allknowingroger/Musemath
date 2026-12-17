# oeis-a162417.R1.H1 — full proof of H1

Step H1: ∀ n p q : ℕ, 2 ≤ n → n ≤ 100 →
IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p →
IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n.

This evidence proves H1 **in full** (not a subcase): the prime gap
straddling n^2 is < 2n for every n = 2, …, 100.  `A162417H1.lean`
contains an explicit certificate table of 99 entries (n, p, q), p the
greatest prime below n^2 and q the next prime.  A Boolean checker
verifies every entry: p, q prime by an own trial-division test proved
sound and complete in the file; p < n^2 ≤ q; q - p < 2n; and no integer
strictly between p and q is prime.  A proved soundness lemma shows
IsGreatest/IsLeast force the given p, q to equal the table values,
hence q - p < 2n.  Table check and coverage check (n runs over
2, …, 100) are kernel `decide`; no `native_decide` (the word appears
only in a comment).

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms A162417H1.h1` = [propext, Classical.choice, Quot.sound]
(table_check: [propext] only).  One Lean file, no claim.json.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease).  Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); queued as Musemath
entry 199.
