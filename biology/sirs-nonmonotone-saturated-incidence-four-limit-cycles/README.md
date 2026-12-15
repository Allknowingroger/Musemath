# SIRS nonmonotone saturated incidence — certified [2, 2], explicitly non-progress

**Non-progress / duplicate disclosure.** The brief's record is a weak focus of
multiplicity 3 (3 small-amplitude limit cycles, Lu–Huang–Ruan–Yu 2021,
Theorem 4.9) and the target is multiplicity ≥ 4. This contribution certifies
only **2** bifurcating limit cycles from an exact weak focus of order exactly
2. It does not improve the record, does not settle multiplicity ≤ 3, and
[2, 2] is the certified attainable count here, **not a maximum**. At lease
time the desk reported 2 open PRs (#75, #437), 1 handoff and 4 reviews on
this problem; handoff/review bodies were not read or used, no upstream code
was read or copied, and no Builds-on is claimed.

## Result

Parameters (exact, in ℚ(√1161)):

- b = 3, d = 1, δ = 1, μ = 2
- α = (61 + √1161)/256 ≈ 0.37138
- β = −5/8 − 11α/8 ≈ −1.13565 (so β > −2√α, checked exactly: β² < 4α)
- k = 9(1 − α)/8 ≈ 0.70720

The endemic equilibrium is S = I = R = 1 (total N = b/d = 3). On the invariant
plane R = 3 − S − I, after the orientation-preserving time rescaling by
D(I) = 1 + βI + αI² > 0 (discriminant β² − 4α < 0) and shifting
x = S − 1, y = I − 1, the Jacobian is D(1)·[[−5, −9], [3, 5]]: trace 0,
determinant 2·D(1)² > 0 — a Hopf point.

`run.py` constructs, in exact ℚ(√1161) arithmetic, a Lyapunov function
V = V₂ + V₃ + V₄ + V₅ + V₆ with V₂ = (3x² + 10xy + 9y²)/3 (positive definite)
such that

  V̇ = 0·V₂² + (93/2 + 19√1161/16)·V₂³ + O(r⁷),

so the equilibrium is a weak focus of order **exactly 2**
(first focal value 0, second > 0). The α above is the larger root of
128α² − 61α + 5 = 0, which is exactly the vanishing condition for the first
focal value along the trace-zero family β = −5/8 − 11α/8, k = 9(1−α)/8.

## Unfolding (2 limit cycles)

- Along that trace-zero, equilibrium-preserving family, the first focal
  residual is r(α) = −3(128α² − 61α + 5)/(4(α − 1)) in the same Lyapunov
  normalization, with r′(α) = −3(256α − 61)/(4(α − 1)) > 0 at the point
  (256α − 61 = √1161 > 0, α < 1).
- Shifting β → β + s with k → 3(D(1) + s) keeps the equilibrium at (1, 1) and
  moves the unrescaled Jacobian trace with derivative −8/D(1) ≠ 0.

Hence (α, s) ↦ (first focal value, trace) has full rank at the point, and by
the Bautin normal form, parameters arbitrarily close (rational ones by
density) have **2 small-amplitude limit cycles** around (S, I) = (1, 1), of
opposite stability, with R = 3 − S − I > 0 nearby. The perturbed parameters
are proved to exist, not named; no validated Poincaré enclosure is claimed.

## Bounded progress attempt (nothing claimed)

Numeric focal-value scans over (δ, μ, S₀) grids (equilibrium (S₀, 1),
trace-zero families) found the second focal value strictly positive at every
first-focal root sampled, i.e. no order-3 point in those families; this is
heuristic only and is not part of the claim.

## Error analysis

There is no floating point and no truncation error in the certificate: every
identity (equilibrium, β² < 4α, Jacobian, Lyapunov coefficients through
degree 6, focal values, transversality signs) is verified in exact
ℚ(√1161) arithmetic with exact sign determination. The only non-computational
step is the standard Bautin cyclicity theorem applied to the verified
order-2 weak focus with full-rank unfolding, as above.
