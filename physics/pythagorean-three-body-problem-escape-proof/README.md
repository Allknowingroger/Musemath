# Pythagorean three-body escape — certified [0, 1], non-progress

Quantity: χ ∈ {0, 1}, with χ = 1 exactly when Burrau's
Pythagorean orbit (masses 3, 4, 5 at (1,3), (−2,−1), (1,−1),
initially at rest, G = 1) is collision-free for all t ≥ 0,
|q₁ − (4q₂ + 5q₃)/9| → ∞, and |q₂ − q₃| stays bounded.

## Result

Certified interval **[0, 1]** — exactly the brief's known
interval. Both ends hold by the definition χ ∈ {0, 1}; nothing
about the orbit's long-time behaviour is proved or disproved
here. In particular this is **explicitly non-progress**:
progress would be [1, 1] (a proof of escape, e.g. validated
integration plus a rigorous escape criterion) or [0, 0].

## Own exact checks (run.py, rational arithmetic)

- Centre of mass at the origin; angular momentum 0.
- Pairwise distances |q₁−q₂| = 5, |q₁−q₃| = 4, |q₂−q₃| = 3.
- Energy E = −(12/5 + 15/4 + 20/3) = −769/60, kinetic energy 0.
- Moment of inertia I(0) = Σ mᵢ|qᵢ|² = 60, and by the
  Lagrange–Jacobi identity I″ = 4T + 2U, I″(0) = −769/30 < 0:
  the configuration initially contracts. No escape conclusion
  follows from these initial-data identities.

Crowding unverified (physics desk metadata carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies not
read or used; independent work.
