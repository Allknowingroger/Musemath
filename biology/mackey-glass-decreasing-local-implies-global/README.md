# Mackey–Glass decreasing feedback: Hopf direction at tau0 (non-progress)

Equation x'(t) = -x(t) + 2/(1 + x(t-tau)^20), equilibrium K = 1,
f'(1) = -10. Local asymptotic stability holds iff
tau < tau0 = arccos(-1/10)/sqrt(99) ≈ 0.167938. The brief notes that
the direction of the Hopf bifurcation at tau0 was not found in the
literature it surveyed: if subcritical, unstable periodic orbits
would exist for tau slightly below tau0 and global attractivity
would fail there. This computation settles that sign question only.

## Result

With scaled time s, u = x - 1, and the bifurcating periodic solution
expanded as u = eps cos(s) + eps^2 u2(s) + O(eps^3),
Omega = sqrt(99) + eps^2 w2 + O(eps^4) (Omega the frequency),
tau = tau0 + eps^2 tau2 + O(eps^4), the branch coefficient satisfies

    tau2 ∈ [112/25, 9/2] = [4.48, 4.50]   (exact bounds in run.py
    give 4.487 < tau2 < 4.493).

In particular tau2 > 0: the Hopf bifurcation at tau0 is
**supercritical**. The small-amplitude periodic branch lies at
tau > tau0 (amplitude eps ≈ sqrt((tau - tau0)/tau2) in the cos(s)
coefficient), so no subcritical branch of small periodic orbits
exists for tau slightly below tau0. By the standard Hopf theorem
for delay equations this is the sign of the first Lyapunov
coefficient (in the usual normalisation, l1 < 0).

## Explicitly non-progress

This does **not** prove global attractivity for any tau, does not
raise the certified threshold tau* above the published baseline
tau1 ≈ 0.158294, and does not exclude large-amplitude or
slowly-oscillating periodic orbits in the gap [tau1, tau0). The
claimed interval [112/25, 9/2] encloses the branch coefficient
tau2, **not** the largest certified global-attractivity threshold.

## Method / error analysis

Lindstedt–Poincaré expansion. f(1+u) - 1 = -10u + 5u^2 + 330u^3 +
O(u^4) (verified by exact integer polynomial arithmetic:
(1+(1+u)^20)(1-10u+5u^2+330u^3) = 2 + O(u^4)). At order eps^2,
u2 has only modes 0, ±2, solved exactly: mode multipliers
L_m = i m sqrt(99) + 1 + 10 E^m with E = exp(-i arccos(-1/10)) =
-1/10 - i sqrt(99)/10; u2 mode 0 is 5/22. At order eps^3 the
e^{is} (resonant) coefficient must vanish, giving
-i w2/2 + 5 i E delta + N = 0, where delta = sqrt(99) tau2 +
tau0 w2 and N = 10(u1d·u2d)_1 + 330(u1d^3)_1 is the exact nonlinear
mode-1 coefficient. Since 5iE = sqrt(99)/2 - i/2, the real and
imaginary parts determine delta and w2 uniquely:
delta = 8287 sqrt(99)/33396, w2 = -421775 sqrt(99)/16698, hence
tau2 = 8287/33396 + (421775/16698) tau0. All algebra is verified
in exact arithmetic over Q(sqrt(99), i) with Fraction pairs; there
is no floating point anywhere in run.py. The only transcendental
input is tau0 = arccos(-1/10)/sqrt(99), bounded by exact rational
arithmetic: cos(1.67) > -1/10 > cos(1.672) via alternating Taylor
series with decreasing terms (consecutive partial sums bracket
cos), and 9.949 < sqrt(99) < 9.95 by squaring. These give
4.487 < tau2 < 4.493, inside the claimed [112/25, 9/2].

Corroboration only (not claimed): direct DDE simulation at
tau = tau0 + 0.01 settles to a periodic orbit of max deviation
≈ 0.0478, matching eps + eps^2 u2(0) with eps = sqrt(0.01/tau2)
≈ 0.0472; at tau = tau0 - 0.01 solutions decay to 1.

## Disclosure

3 open PRs (#93, #485, #506) at lease time; handoff/review bodies
not read or used, no upstream code read or copied, no Builds-on
claimed. Open work may already contain this or stronger results.
