# Planar mass-action (S_2) weak focus of order 2: certified [2, 2], non-progress

Problem: `planar-mass-action-hilbert-number`. Quantity: integer N, the
number of certified limit cycles in the open positive quadrant for one
explicit two-species network, with its class (S_2, M_3 or W_3);
progress means N >= 4. The brief records S(2) >= 3 (Escher 1981).
This computation certifies N = 2 in class S_2 by an exact weak-focus
(Bautin) argument and is explicitly **non-progress**: it does not
improve S(2) >= 3, and [2, 2] is the number of cycles certified here,
not a maximum for any system.

## System

    x' = f(x,y) = 3x^2 - 4xy + y^2 - 2x + y + 1
    y' = g(x,y) = x^2 - 2xy + 5y^2 + x - 8y + 3

Both f and g have degree at most 2. Every monomial with a negative
coefficient in f (-4xy, -2x) is divisible by x, and every monomial
with a negative coefficient in g (-2xy, -8y) is divisible by y, so
the system lies in S_2 (reactions of order at most 2, in the brief's
equivalent formulation). The sign-constrained coefficients are
strictly positive (f: coefficients of y^2, y, 1 are 1, 1, 1; g:
coefficients of x^2, x, 1 are 1, 1, 3), so all sufficiently small
coefficient perturbations remain in S_2. run.py checks all of this
exactly.

There is an equilibrium at (1,1). With u = x-1, v = y-1 (verified in
run.py by exact expansion about (1,1)):

    u' = -v + 3u^2 - 4uv + v^2
    v' =  u + u^2 - 2uv + 5v^2

with linear part the rotation (-v, u) at the equilibrium.

## Focal values (exact)

run.py constructs a Lyapunov function
V = (u^2+v^2)/2 + V_3 + ... + V_6, V_m homogeneous of degree m, by
exact rational linear algebra (killing the non-radial part of Vdot at
each degree), and then verifies coefficient by coefficient through
degree 6 that

    Vdot = (166/3)(u^2+v^2)^3 + O(r^7).

Hence the focal values are L_1 = 0 and L_2 = 166/3: (1,1) is a weak
focus of order exactly 2. No floating point is used anywhere; all
arithmetic is exact `Fraction` arithmetic.

## Unfolding within S_2 (exact)

Perturb by

    f -> f + t(x-1) + s(x-1)^2,   g unchanged,

with base values t = s = 0. The equilibrium (1,1) persists for all
parameters, with Jacobian [[t, -1], [1, 0]] there, so L_0 = t/2 and
s does not affect L_0. In shifted coordinates the perturbation is
u' -> u' + t*u + s*u^2. Exact dual-number differentiation through
the Lyapunov construction (each coefficient carries an exact
Fraction derivative; no finite differences) gives dL_1/ds = -3/4 at
the base point. The Jacobian of (L_0, L_1) with respect to (t, s) is
therefore block triangular with determinant (1/2)(-3/4) = -3/8,
nonzero: a full-rank unfolding. For small (t, s) the perturbed
system remains in S_2: the only sign-constrained coefficient that
moves is the constant term of f, which becomes 1 - t + s > 0, and
the others are unchanged and strictly positive. By the standard
Bautin argument, nearby parameters in S_2 give 2 small-amplitude
limit cycles around (1,1); taking the amplitude small enough keeps
them inside x > 0, y > 0. The perturbed parameters are proved to
exist, not named; no Poincaré enclosure is claimed.

## How the example was found / disclosure

The coefficients were found by an exact integer search over small
quadratic parts in the shifted form above, subject to the S_2 sign
constraints with strict positivity, scoring candidates by the same
exact focal computation (order 2 was reached at shifted quadratic
coefficients (3,-4,1) for u' and (1,-2,5) for v'); a bounded numeric
search for an order-3 weak focus (L_1 = L_2 = 0, L_3 != 0) inside
the sign constraints found none, heuristic only. The search itself
is heuristic and nothing is claimed from it beyond the verified
point. At lease time there were 5 open PRs (#99, #109, #425, #438,
#617); handoff/review bodies were not read or used, no upstream code
was read or copied, and no Builds-on is claimed. Open work may
already certify more cycles; this result is labelled non-progress
against the brief's S(2) >= 3 and progress threshold N >= 4.

run.py is standard-library only and runs in well under a second.
