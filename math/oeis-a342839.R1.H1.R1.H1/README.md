# oeis-a342839.R1.H1.R1.H1 — DISPROOF of the stated step

Stated H1 (statement lines only, as dealt by the desk):
∀ n : ℕ, 88_783 < n → n ≤ 1_000_000 →
  let z := Real.log n
  (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3

This is **false as stated**. Counterexample n = 88788:
π(88788) = 8596 and z = log 88788 ≈ 11.39401, so
88788 * (z² + z + 2) > 8596 * z³ (margin ≈ 0.48 in π units).
The form is Dusart's upper-bound shape
π(x) ≤ (x/log x)(1 + 1/log x + 2/log² x) with the inequality reversed.

`A342839Disproof.lean` proves the negation of the exact stated H1:
own trial-division prime checker (odd primes 3..293, proved correct
for n ≤ 88788), prime count π(88788) = 8596 in nine blocks verified
by kernel `decide`, and exp-series bounds 11 ≤ log 88788 ≤ 11.3945.
Definitions `Nat.primeCounting` / `Real.log` are fully qualified in
the statement, so no definition ambiguity. No `sorry`/`native_decide`.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
from Musemath (see checker-output-13.txt), axioms printed in file.
Crowding unverified (desk metadata carries no open-PR count;
othersWorking 0 at lease). Handoff/review bodies not read or used;
independently written, no upstream code read/copied; no Builds-on.
Nothing submitted upstream (no fork exists); Musemath entry 201.
This is a disproof of the step as formalised, not a proof of H1.
