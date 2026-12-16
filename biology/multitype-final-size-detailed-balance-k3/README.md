# Multitype SIR final size under detailed balance — exact identities (iteration 40)

Problem: `multitype-final-size-detailed-balance-k3` (Bizzotto–Ball–Britton
Conjecture 3.1, k = 3, |A| = 3). Lean contract.

**Explicitly non-progress.** This does not prove Conjecture 3.1 for
k = 3: no maximiser existence, interiority, or stationarity is proved,
and the Theorem 3.5 bound τ* is not addressed. Duplicate-disclosed:
5 open PRs (#49, #82, #111, #250, #534); handoff/review bodies not read
or used; no upstream code read or copied; no Builds-on.

## What is proved (`MultitypeFinalSize.lean`, sorry-free)

In the symmetric formulation `S i j = π i * m i j` (detailed balance =
symmetry of `S`; row sums `∑ j, S i j = π i * r i`), for `Fin 3` types:

1. `final_log_of_exp` — the exponential final-size equation implies
   `π j * (-log (1 - τ j)) = ∑ i, S i j * τ i`.
2. `weighted_log_identity` — every final-size solution satisfies
   `∑ j, π j * (-log (1 - τ j)) = ∑ i, π i * r i * τ i`
   (symmetry not needed).
3. `uniform_is_final_size` — if all row-sum rates equal `r`, a uniform
   `τ` with `1 - τ = exp (-(r * τ))` solves the final-size equation
   for every type and every symmetric `S` with those row sums.
   Existence of the scalar solution, maximality and uniqueness are
   not addressed.
4. `stationarity_iff` — `1 / (1 - τ) - r = c ↔ τ = 1 - 1 / (c + r)`
   for `τ < 1`.
5. `tau_bounds_of_stationarity` — stationarity with `c, r > 0` and
   `τ > 0` forces `τ < 1` and `c + r > 1`.
6. `average_eq_of_stationarity` — stationarity at all three types
   gives overall attack fraction `1 - ∑ i, π i / (c + r i)`
   (when `∑ i, π i = 1`).
7. `stationarity_c_identity` — a final-size solution satisfying
   stationarity at all three types forces the exact constraint
   `∑ i, π i * log (c + r i) = ∑ i, π i * r i * (1 - 1 / (c + r i))`
   on the constant `c`.

## Verification

Lean v4.33.1 / Mathlib v4.33.1 (pinned), `lake env lean` exit 0,
no sorry/admit/native_decide, `#print axioms` =
[propext, Classical.choice, Quot.sound] for all seven theorems.
See `checker-output-40.txt` in the workspace root.
