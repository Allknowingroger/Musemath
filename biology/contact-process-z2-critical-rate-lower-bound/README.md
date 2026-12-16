# Contact process on Z^2: certified lower bound lambda_c >= 9/25 = 0.36 (non-progress)

**Explicitly non-progress.** The brief's record is lambda_c(Z^2) >= 0.362
(Cho 2025, level-2 LP bootstrap) and progress requires a certified
lambda* > 0.362. This certificate proves lambda_c >= 9/25 = 0.36, below
the record; it settles nothing and does not improve any known bound.
Duplicate-disclosed: 9 open PRs (#74, #198, #328, #406, #408, #415, #507,
#1070, #1093) exist on this problem; handoff/review bodies were not read
or used, no upstream code was read or copied, and open work may already
certify this or stronger. No Builds-on is claimed.

## Claim semantics

`claim.json` is `{"interval": ["9/25", "971/500"]}`, an enclosure of
lambda_c(Z^2): the lower endpoint 9/25 = 0.36 is the certified bound
proved here; the upper endpoint 971/500 = 1.942 is **cited** from the
brief (rigorous upper bound for the 1D contact process) via restriction
to a line: in the graphical coupling, infections from off the line only
add, so the Z^2 process dominates the 1D process on a line and
lambda_c(Z^2) <= lambda_c(Z) <= 1.942. The upper endpoint is not
computed here (the brief's Monte Carlo value is about 0.4122).

## Method (exact rational dual certificate)

Window W = diamond of radius 2 (13 sites); inner sites I = plus shape
(centre and its four neighbours), whose flip rates depend only on W.
`run.py` embeds 143 exact rational multipliers (denominator 10^7) for
terms of two kinds, each of expectation zero under every
translation-invariant invariant measure mu:

- stationarity terms: multiplier * (L f_A)(xi) for nonempty A subset I,
  f_A = prod_{i in A} xi_i, L the contact-process generator at
  lambda = 9/25 (recovery rate 1; infection rate lambda * infected
  neighbours), computed in `run.py` directly from the flip definition;
  E_mu[L f_A] = 0 by invariance;
- translation terms: multiplier * (prod_{i in A} xi_i - prod_{i in A0} xi_i)
  with A0 a translate of A (asserted in `run.py`); expectation zero by
  translation invariance.

So F = sum of terms has E_mu[F] = 0. `run.py` enumerates all 2^13 window
configurations and verifies in exact rational arithmetic that
F(xi_W) >= xi_centre pointwise (minimum slack exactly 0, attained at the
all-healthy configuration where F = 0; all other configurations have
slack at least about 0.01 by construction margin, before rounding).
Hence infection density rho = E_mu[xi_centre] <= 0, so rho = 0: no
nontrivial translation-invariant invariant measure exists at
lambda = 9/25, and lambda_c(Z^2) >= 9/25 (above lambda_c the upper
invariant measure is translation invariant with rho > 0).

## How the multipliers were found (search only, not part of the proof)

Floating-point LP dual of the finite-window relaxation (positivity,
normalisation, translation invariance of moments of order <= 4 on W,
stationarity for monomials on I; objective = density), solved as an
L1-regularised feasibility problem with margin 0.01 by a cutting-plane
method (separation by exact enumeration / subset-sum transform over all
window configurations), then rounded to denominator 10^7. Floating
point is search only: `run.py` re-verifies the pointwise inequality
exactly, so rounding cannot create a false certificate.

Bounded attempts disclosure (heuristic only, nothing claimed): the same
relaxation's threshold is about 0.362 (multipliers blow up at
lambda = 0.362; at lambda = 0.363 with moments up to order 6 the
feasibility LP was infeasible/numerically singular), consistent with
Cho's level-2 bound; a larger 21-site window cutting-plane attempt at
lambda = 0.364 was run boundedly and did not converge to a certificate
in the time spent, so nothing is claimed from it.
