# Sherrington–Kirkpatrick ground-state energy — certified [499/1000, 399/500], non-progress

Quantity: `P_* = lim N^{-1} max_σ H_N(σ)` for
`H_N(σ) = N^{-1/2} Σ_{i<j} g_ij σ_i σ_j`, `g_ij` independent standard
Gaussians (maximisation convention of the statement).

## Result

Certified interval **[499/1000, 399/500] = [0.499, 0.798]**.
**Explicitly not progress**: the brief's progress bar is a certified
enclosure of width below `10^-3` (target width `10^-6` around
`0.76316…`); this interval has width `0.299`. The lower end is an
elementary second-moment bound (any `c < 1/2` works); the upper end
is the brief's explicitly allowed known bound `√(2/π)`, rounded up.

## Lower end 499/1000 (second-moment method)

Fix `c = 499/1000`, so `4c² < 1`, and let `Z` count configurations
`σ ∈ {±1}^N` with `H_N(σ) ≥ cN`. Write `P_N = N^{-1} max_σ H_N(σ)`.

*First moment.* Each `H_N(σ)` is centred Gaussian with variance
`v = (N-1)/2`. Integrating its density over `[cN, cN+1]`,
`P(H_N(σ) ≥ cN) ≥ (2πv)^{-1/2} exp(-(cN+1)²/(2v))`, and
`(cN+1)²/(N-1) = c²N + O(1)`. Hence
`log E Z ≥ N(log 2 - c²) - O(log N)`.

*Second moment.* For a pair `(σ, τ)` of overlap
`q = N^{-1} Σ_i σ_i τ_i`, exact counting gives
`Cov(H_N(σ), H_N(τ)) = (Nq² - 1)/2`, so
`Var(H_N(σ) + H_N(τ)) = N(1 + q²) - 2 ≤ N(1 + q²)`. A Gaussian
Chernoff bound on the sum gives
`P(both ≥ cN) ≤ exp(-2c²N/(1+q²))`.
There are `2^N · C(N, N(1-q)/2)` pairs of overlap `q`, and
`C(N,k) ≤ exp(N·H(k/N))` (one term of `(p + (1-p))^N = 1` at
`p = k/N`), where `H` is binary entropy (nats). Moreover
`H((1-q)/2) ≤ log 2 - q²/2`: indeed
`log 2 - H((1-q)/2) = ½[(1+q)log(1+q) + (1-q)log(1-q)]`, whose
derivative in `q` is `artanh q ≥ q`, so it is at least `q²/2`.
The pair exponent is therefore at most
`2 log 2 - q²/2 - 2c²/(1+q²)`, and
`-q²/2 - 2c²/(1+q²) + 2c² = q²(4c² - 1 - q²)/(2(1+q²)) ≤ 0`
because `4c² < 1`. Summing over at most `N+1` overlap values,
`E Z² ≤ (N+1) exp(2N(log 2 - c²))`.

*From moments to `P_*`.* Paley–Zygmund gives
`P(P_N ≥ c) = P(Z > 0) ≥ (E Z)²/E Z² ≥ exp(-O(log N))`.
Gaussian concentration (Borell–TIS) for the supremum `P_N`, whose
variance proxy is `max_σ Var(H_N(σ)/N) = (N-1)/(2N²) < 1/(2N)`,
gives `P(P_N ≥ E P_N + t) ≤ exp(-N t²)` for every `t > 0`. If
`E P_N ≤ c - t` then `P(P_N ≥ c) ≤ exp(-N t²)`, contradicting the
Paley–Zygmund lower bound for large `N`; hence
`liminf E P_N ≥ c`. Finally `E P_N → P_*`: `P_N → P_*` a.s. by the
statement, and `E P_N²` is bounded (`Var(P_N) ≤ 1/(2N)` by Gaussian
concentration, and `E|P_N|` is bounded by the standard finite
Gaussian maximum bound `E max_σ |H_N(σ)| ≤ √(2v log 2^{N+1})`), so
a.s. convergence plus `L²` boundedness gives `L¹` convergence.
Therefore `P_* ≥ 499/1000`.

`run.py` verifies the exact algebraic steps in rational/integer
arithmetic: `4c² < 1` and the exponent identity on a rational grid,
the covariance formula by enumeration for `N ≤ 8`, the binomial
entropy bound `C(N,k)(k/N)^k(1-k/N)^{N-k} ≤ 1` for `N ≤ 30`, and the
Chernoff exponent comparison. The analytic steps (Gaussian density
integral, Chernoff bound, entropy derivative, Paley–Zygmund,
Borell–TIS, `L¹` convergence) are proved/sketched above; the two
standard named inputs are Borell–TIS concentration and the a.s.
convergence stated in the brief.

## Upper end 399/500

The brief's quantity field explicitly allows `√(2/π)` above as a
known bound, rounded up to a rational. `run.py` verifies exactly
that `(399/500)² > 2/(31415/10000) > 2/π` (using `π > 3.1415`), so
`399/500 > √(2/π) ≥ P_*`. This end is cited from the brief, not
proved here.

## Disclosure

Duplicate/crowding status: desk metadata for physics carries no
open-PR count, so crowding is unverified; the scout and working
leases both showed othersWorking 0. Handoff and review bodies were
not read or used, no upstream code was read or copied, and there is
no Builds-on. This is an independent elementary enclosure, honestly
labelled non-progress against the brief's width target.
