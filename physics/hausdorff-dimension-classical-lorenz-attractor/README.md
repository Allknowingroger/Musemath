# Hausdorff dimension of the classical Lorenz attractor

Certified enclosure **[2, 12007/5000] = [2, 2.4014]** for
d = dim_H Λ, Λ the classical Lorenz attractor
(σ = 10, ρ = 28, β = 8/3), as defined in the brief.

## Explicitly non-progress

This is exactly the brief's known bound 2 ≤ d ≤ 2.4014.
Progress would be an explicit lower bound d ≥ 2 + ε, or an upper
bound below 2.4013 (numerical value ≈ 2.06). Neither is claimed:
the lower end carries no margin, and the upper end 2.4014 is
above 2.4013.

## Ends of the interval (cited from the brief, not proved here)

- Lower end 2: the brief states d > 2 (Moreira, Pacifico and
  Romaña 2020 for geometric Lorenz attractors; Tucker 2002 showed
  the classical attractor is geometric Lorenz), with no explicit
  margin. Cited, not proved here.
- Upper end 12007/5000: the brief states d is at most Leonov's
  Lyapunov-dimension bound
  3 − 2(σ+1+β)/(σ+1+√((σ−1)²+4σρ)) = 3 − (82/3)/(11+√1201)
  = 2.40131…. Cited, not proved here. `run.py` verifies exactly,
  in rational arithmetic, that this expression is ≤ 12007/5000
  (equivalently √1201 ≤ 410000/8979 − 11, checked by squaring),
  and also that it exceeds 2.4013, so no progress below the
  brief's bar is being claimed by rounding.

## Own weaker checks (proved here, far from progress)

1 ≤ d ≤ 3:

- d ≤ 3 because Λ ⊂ ℝ³.
- d ≥ 1 because Λ is the closure of the unstable manifold of the
  origin. The Jacobian at the origin has eigenvalues −β and the
  roots of λ² + (σ+1)λ + σ(1−ρ) = 0, i.e. λ² + 11λ − 270 = 0,
  with discriminant 1201 > 121 = 11² (exact, in `run.py`), so
  there is a positive eigenvalue (−11+√1201)/2 > 0 and the
  unstable manifold is a nonconstant smooth curve through the
  origin; Λ contains a smooth arc, hence dim_H Λ ≥ 1.

## Disclosure

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).
