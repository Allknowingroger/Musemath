# Nicholson blowflies: Hopf branch coefficient at c = 2 (non-progress)

**Explicitly non-progress for Smith's conjecture.** This certifies
neither a counterexample periodic orbit at tau < tau_c nor global
attractivity anywhere in the Liz–Tkachenko–Trofimchuk gap. It
computes exactly the direction of the Hopf bifurcation at one
parameter point, in the spirit of the brief's remark that the
analogous Wright conjecture needed computer assistance near its
Hopf point. Duplicate-disclosed: 5 open PRs on this problem may
already contain this or stronger work; handoff/review bodies were
not read or used, no upstream code was read or copied.

## Result

For x' = -x + q x(t-tau) e^{-x(t-tau)} at c = ln q - 1 = 2
(q = e^2, equilibrium x* = 3), the Hopf point is
omega = sqrt(3), tau0 = 2 pi/(3 sqrt(3)) ≈ 1.2092. Writing the
bifurcating branch as tau = tau0 + eps^2 tau2 + O(eps^4) with
u = x - 3 = eps cos(s) + O(eps^2), the exact coefficient is

    tau2 = 1/72 + tau0/16 ∈ [89/1000, 9/100]  (≈ 0.08946),

so tau2 > 0: the Hopf bifurcation is **supercritical** — small
periodic orbits exist for tau slightly above tau0, and no small
periodic orbits bifurcate into tau < tau0. The interval encloses
tau2 only; it is not a certified global-attractivity threshold
and does not exclude large-amplitude periodic orbits in the gap
(at c = 2 the LTT criterion gives global attractivity only for
e^{-tau} > 2 ln(6/5), i.e. tau ≲ 1.008, leaving (1.008, 1.209)).

## Method / error analysis

Shifted equation: u' = -u - 3 + (3 + u_tau) e^{-u_tau}
= -u - 2 u_tau + (1/2) u_tau^2 + 0·u_tau^3 + O(u_tau^4)
(coefficients asserted exactly). Lindstedt–Poincaré expansion
u = eps cos s + eps^2 u2 + eps^3 u3, Omega = omega + eps^2 w2,
tau = tau0 + eps^2 tau2, phase correction
delta = w2 tau0 + omega tau2. At eps^2, u2 = A + Re[U e^{2is}]
with A = 1/12, U = 1/48 + i/(48 sqrt(3)), verified against its
defining linear equation. At eps^3 the resonant (e^{is})
solvability condition is
w2 + delta + i omega delta + (2 omega - 2i)K/c = 0 with
K = b(A + U/2) + 3d/8 (b = 1/2, d = 0), verified exactly with
delta = sqrt(3)/72, w2 = -sqrt(3)/16. Hence
tau2 = (delta - w2 tau0)/omega = 1/72 + tau0/16 identically.
All algebra is exact rational arithmetic in Q(sqrt(3), i)
(Fraction pairs, asserted equalities — no floating point).
tau0 is bounded rationally: pi by the Machin identity
pi = 16 arctan(1/5) - 4 arctan(1/239) with alternating-series
brackets in exact Fractions, sqrt(3) by squaring rational
bounds. The asserted chain lo < tau2_lo < tau2_hi < hi makes
[89/1000, 9/100] a rigorous enclosure. Standard Hopf theory for
delay equations (simple pair ±i omega crossing transversally,
tau2 ≠ 0) then gives the supercritical branch statement; that
analytic step is cited, not formalised here.

Corroboration only (not part of the certificate): direct DDE
simulation at tau0 + 0.0018 / +0.0008 settled onto a small
periodic orbit of amplitude ≈ eps = sqrt((tau-tau0)/tau2), and
at tau0 - 0.0002 decayed toward equilibrium.
