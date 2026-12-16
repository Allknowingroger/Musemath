# Cubic Kolmogorov weak focus of order 4: certified [4, 4], non-progress

Problem: `cubic-kolmogorov-hilbert-number`. Quantity: integer N, the
number of certified limit cycles in the open first quadrant for one
explicit cubic Kolmogorov system. Record to beat: 6. This computation
certifies N = 4 by route B of the brief (small-amplitude Bautin
argument) and is explicitly **non-progress**: it does not improve
H_K(3) >= 6, and [4, 4] is the number of cycles certified here, not a
maximum for any system.

## System

    x' = x p(x,y),  y' = y q(x,y)
    p = x^2 + 2xy - 2y^2 - 4x + y + 2
    q = -2x^2 + 2xy + 2y^2 + 3x - 6y + 1

p and q are quadratic, so the system is cubic Kolmogorov; the axes are
invariant and the open first quadrant is invariant. There is an
equilibrium at (1,1). With u = x-1, v = y-1 (verified in run.py by
exact expansion about (1,1)):

    p = -v + (u^2 + 2uv - 2v^2),   q = u + (-2u^2 + 2uv + 2v^2),
    u' = (1+u) p,                   v' = (1+v) q,

with linear part the rotation (-v, u) at the equilibrium.

## Focal values (exact)

run.py constructs a Lyapunov function
V = (u^2+v^2)/2 + V_3 + ... + V_10, V_m homogeneous of degree m, by
exact rational linear algebra (killing the non-radial part of Vdot at
each degree), and then verifies coefficient by coefficient through
degree 10 that

    Vdot = (1/2)(u^2+v^2)^5 + O(r^11).

Hence the focal values are L_1 = L_2 = L_3 = 0 and L_4 = 1/2: (1,1) is
a weak focus of order exactly 4. No floating point is used anywhere;
all arithmetic is exact `Fraction` arithmetic.

## Unfolding (exact)

Perturb within cubic Kolmogorov systems by

    p -> t*u - v + (a u^2 + 2uv + c v^2),
    q -> u + (-2u^2 + 2uv + e v^2),

with base values t = 0, a = 1, c = -2, e = 2. The equilibrium (1,1)
persists for all parameters, with Jacobian [[t, -1], [1, 0]] there, so
L_0 = t/2 and (a, c, e) do not affect L_0. Exact dual-number
differentiation through the Lyapunov construction (each coefficient
carries an exact Fraction derivative; no finite differences) gives

    d(L_1,L_2,L_3)/d(a,c,e) =
      [[1,        3/4,       0     ],
       [-283/24,  -749/96,   1/6   ],
       [54871/256, 422275/3072, -731/192]]

with determinant -1/12. The full Jacobian of (L_0, L_1, L_2, L_3)
with respect to (t, a, c, e) is therefore block triangular with
determinant (1/2)(-1/12) = -1/24, nonzero: a full-rank unfolding.
By the standard Bautin argument, nearby parameters give 4
small-amplitude limit cycles around (1,1); taking the amplitude small
enough keeps them inside x > 0, y > 0. The perturbed parameters are
proved to exist, not named; no Poincaré enclosure is claimed.

## How the example was found / disclosure

The coefficients were found by an exact integer search over small
quadratic parts P_2, Q_2 in the shifted form above, scoring candidates
by the same exact focal computation (order 4 was reached at
(a,b,c,d,e,f) = (1,2,-2,-2,2,2)); the search itself is heuristic and
nothing is claimed from it beyond the verified point. At lease time
there were 4 open PRs (#134, #193, #349, #429); handoff/review bodies
were not read or used, no upstream code was read or copied, and no
Builds-on is claimed. Open work may already certify more cycles; this
result is labelled non-progress against the brief's record of 6.

run.py is standard-library only and runs in well under a second.
