# oeis-a007374.R1.H1.R2.H1 — subcases (explicitly non-progress)

For `x > 0` with `1806^2 ∣ x`, `8 ∣ x`, `¬ 16 ∣ x` and the
stated squared-prime condition, a totient duplicate `y ≠ x` is
proved whenever at least one of `5, 13, 29, 173, 3613` does not
divide `x`, by `y = q*x/(q-1)`; under `27 ∣ x` also whenever
`¬ 37^2 ∣ x`. In the remaining case all five primes divide `x`
and hence their squares divide `x`. The full H1 is untouched.

Lean/Mathlib v4.33.1, `lake env lean` exit 0, no `sorry`/`admit`/
`native_decide`, axioms [propext, Classical.choice, Quot.sound].
Crowding unverified; independently written; handoffs/reviews not read
or used. Desk dealing was unavailable (`main_index_unavailable`)
during this iteration, so no lease or desk notes were obtained
(disclosed).
