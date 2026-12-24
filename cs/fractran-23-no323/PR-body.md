# CS result: fractran-23-no323 (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(does the 3/2 walk from (1, 2) ever make y negative? —
undecided). Proved: x strictly increases; next term even
iff x ≡ 1 or 2 (mod 4); y + t = y₀ + 3·(even-term count), so
y < 0 needs fewer than a third of terms even; run scaling
identities 2ⁿ(xₙ + 1) = 3ⁿ(x₀ + 1) over odd runs and
2ⁿ(xₙ + 2) = 3ⁿ(x₀ + 2) over even runs, hence 2ⁿ ∣ x₀ + 1
resp. 2ⁿ ∣ x₀ + 2; y ≥ 0 for the first 10000 steps (kernel
decide, disclosed). Search: exact simulation 2,000,000
steps, min y = 1 at t = 1 only, y ≈ t/2, longest runs
18 odd / 17 even; 490 of starts x₀ ≤ 2000 with y₀ = 2 do go
negative within 2000 steps, so the start (1, 2) is special;
no potential-function or run-length bound proving y ≥ 0
was found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
standard axioms. Crowding unverified, othersWorking 0,
independently written, handoffs not read or used. Nothing
submitted upstream (no fork); Musemath entry 427 QUEUED
behind 426.
