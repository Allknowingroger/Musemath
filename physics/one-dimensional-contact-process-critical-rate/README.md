# Critical infection rate of the 1D contact process: [1/2, 971/500]

Certified enclosure of λ_c for the basic one-dimensional
nearest-neighbour contact process with recovery rate 1 and
infection rate λ per infected–healthy neighbour pair, started from
{0}, λ_c = inf{λ > 0 : survival probability ρ(λ) > 0}, as defined
in the brief.

**Explicitly non-progress.** The brief records the refereed
enclosure 1.5517 ≤ λ_c ≤ 1.942. The lower end proved here (1/2) is
far weaker than 1.5517, and the upper end is the brief's explicitly
allowed cited bound, not a new result. Duplicate/crowding status:
desk metadata for physics carries no open-PR count, so crowding is
unverified; handoff/review bodies were not read or used and no
upstream code was read or copied. Independently written.

## Lower end λ_c ≥ 1/2 (infection-path counting)

Use the graphical construction: each site x ∈ ℤ carries recovery
marks as a rate-1 Poisson process, and each ordered neighbour pair
x → x±1 carries infection arrows as a rate-λ Poisson process, all
independent. An infection path from (0,0) to (x,t) is a
right-continuous piecewise-constant path starting at 0, jumping
only along infection arrows, and never sitting on a site at a time
when that site has a recovery mark. If A_t (started from {0}) is
nonempty, such a path exists (trace the ancestry of any infected
site at time t backwards).

Fix k ≥ 0 and a direction sequence, determining sites
x_0 = 0, x_1, …, x_k with x_{i+1} = x_i ± 1. Count realisations:
tuples 0 < t_1 < … < t_k < t such that an arrow x_{i-1} → x_i
occurs at each t_i and no recovery mark falls on x_i during
[t_i, t_{i+1}] (with t_0 = 0, t_{k+1} = t). The expected number of
such tuples is

  ∫_{0<t_1<…<t_k<t} λ^k · P(no recovery marks on the segments) dt_1…dt_k.

The segments are disjoint subsets of ℤ × [0,t] of total length t
(even when a site is revisited, the time intervals are disjoint),
and recovery marks are rate-1 Poisson on each site, so the
probability is e^{−t} regardless of the tuple. The simplex has
volume t^k/k!, so the expected count is λ^k e^{−t} t^k/k!. There
are 2^k direction sequences, and existence of a path implies at
least one realisation, so by Markov's inequality / union bound

  P(A_t ≠ ∅) ≤ e^{−t} Σ_{k≥0} (2λt)^k/k! = e^{(2λ−1)t}.

For every λ < 1/2 the right side tends to 0 as t → ∞, hence
ρ(λ) = P(A_t ≠ ∅ for all t) = 0. Therefore
λ_c = inf{λ : ρ(λ) > 0} ≥ 1/2. (No claim is made at λ = 1/2
itself; the infimum bound is what is used.)

## Upper end λ_c ≤ 971/500 = 1.942 (cited)

This is the brief's explicitly allowed known bound λ_c ≤ 1.942
(Liggett 1995), cited, not proved here. 971/500 = 1942/1000
exactly, checked in run.py.

## Verification

run.py performs only exact rational checks: 2·(1/2) = 1 (the
path-counting exponent 2λ − 1 is negative exactly below the lower
end), 971/500 = 1942/1000, and the interval width. It prints the
interval [1/2, 971/500]. The probabilistic argument above is the
mathematical content; there is no floating-point or Monte Carlo
component and no error term to bound.
