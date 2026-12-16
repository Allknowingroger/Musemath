# Feliu–Helmer network with exactly three positive steady states (non-progress)

Instance of network (30): n = 2, a = (0,3), b = (1,2), so the single
reversible non-flow reaction is 3X2 <-> X1 + 2X2 with rates
l1 = l2 = 1/256, plus flows Xi <-> 0 with c = (1,1), kappa = (50,1).
All rate constants are positive rationals and a_i != b_i.

With s = l1*x2^3 - l2*x1*x2^2, the steady-state equations are
s - x1 + 50 = 0 and -s - x2 + 1 = 0, hence x1 = 50 + s, x2 = 1 - s,
with positivity exactly -50 < s < 1. Substitution gives
F(s) = (1/256)(1-s)^3 - (1/256)(50+s)(1-s)^2 - s
     = (1/256)(1-s)^2(-49-2s) - s,
a cubic with leading coefficient -1/128. run.py verifies the closed
form and degree exactly with rational arithmetic (finite differences),
and evaluates F(-20) = 1151/256 > 0, F(-10) = -949/256 < 0,
F(-2) = 107/256 > 0, F(0) = -49/256 < 0 exactly. By continuity F has
a root in each of (-20,-10), (-10,-2), (-2,0); a cubic has at most
three real roots, so these are all. Each root gives a distinct
positive steady state (x1,x2) = (50+s, 1-s), with x1 in (30,40),
(40,48), (48,50) and x2 in (11,21), (3,11), (1,3). The network
therefore has exactly three positive steady states.

This is explicitly non-progress: it shows the conjectured maximum
three (Conjecture 4.1) is attained, but disproving the conjecture
requires an instance with at least four positive steady states, and
proving it requires a bound for all networks. Neither is claimed.
[3,3] is the exact steady-state count of this instance, not a bound
on the maximum. Found by random search over small exponent pairs and
log-uniform rates using the univariate s-reduction, then rounding to
the rational parameters above; a bounded random scan (n = 2,3,
exponents <= 4, 88000 samples) never saw more than three sign-change
roots, heuristic only, nothing claimed from it.

Duplicate disclosure: 6 open PRs (#62, #182, #239, #259, #286, #530)
at lease time; handoff/review bodies not read or used, no upstream
code read or copied, no Builds-on claimed. Route: desk next re-dealt
only skip-list problems across 8 bounded attempts; this problem was
leased by explicit id after a 12-candidate crowding scout.
