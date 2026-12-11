# Critical nuclear charge for binding two electrons: Z_c ≤ 0.91109

Claim: **1/2 ≤ Z_c ≤ 0.91109**, improving the brief's progress bar for the
upper end (below 0.9111). The lower end is Lieb's bound: a nucleus of charge
Z binds at most N < 2Z + 1 electrons, so binding two electrons needs
Z ≥ 1/2. The upper end is certified by `run.py` as follows.

## Trial function

At the rational charge Z = 91109/100000 = 0.91109, take the Hylleraas-type
trial function, in coordinates s = r1 + r2, t = r1 − r2, u = |r1 − r2|,

  ψ = exp(−α s) Σ c_i (α s)^a (α t)^(2b) (α u)^k,

summed over a + 2b + k ≤ 10 (161 terms), with α = 21/50. The coefficients
c_i embedded in `run.py` were obtained by solving the generalised
eigenvalue problem for this basis in floating point (with the overlap
matrix's small-eigenvalue directions truncated); how they were found is
irrelevant to the certificate, because `run.py` re-evaluates the Rayleigh
quotient of exactly this ψ in exact rational arithmetic and asserts

  ⟨ψ|H_Z|ψ⟩ / ⟨ψ|ψ⟩ < −Z²/2

(the exact difference is about −6.12 × 10⁻⁶). Hence
inf σ(H_Z) < −Z²/2 at Z = 0.91109, so by the definition
Z_c = inf{Z : inf σ(H_Z) < −Z²/2} we get Z_c ≤ 0.91109.

ψ is symmetric under electron exchange (only even powers of t), smooth,
and exponentially decaying, so it lies in the form domain of H_Z and the
variational bound applies.

## Exact evaluation of the integrals

With the Hylleraas volume element
d³r1 d³r2 = π² (s² − t²) u ds dt du over s ≥ 0, t ∈ [−s, s], u ∈ [|t|, s]
(the constant π² cancels in the quotient), every matrix element is an
integral of a polynomial times exp(−2α s) over that region:

- Overlap: ∫ exp(−2α s) P Q (s² − t²) u ds dt du.
- Potential: (s² − t²) u · [−Z(1/r1 + 1/r2) + 1/u]
  = −4 Z s u + (s² − t²), using 1/r1 + 1/r2 = 4s/(s² − t²).
- Kinetic: writing A = ψ_s, B = ψ_t, C = ψ_u with the exponential factor
  stripped (so A includes the −α term), and using
  ∇₁ψ = (A + B) r̂₁ + C û, ∇₂ψ = (A − B) r̂₂ − C û with
  r̂₁·û = (u² + st)/((s + t) u), r̂₂·û = (st − u²)/((s − t) u),
  the kinetic integrand divided by π² is the polynomial
  (s² − t²) u (A_P A_Q + B_P B_Q + C_P C_Q)
  + ½[ C_P((A_Q + B_Q)(u² + st)(s − t) − (A_Q − B_Q)(st − u²)(s + t))
       + P ↔ Q ]
  times exp(−2α s), for basis functions P, Q.

Each monomial integral is elementary: substituting t = s x, u = s y, the
s-integral is a Gamma value (a factorial, since all exponents are
integers) divided by a power of 2α, and the (x, y)-integral over
x ∈ [−1, 1], y ∈ [|x|, 1] is a rational number (odd powers of t integrate
to zero). `run.py` implements these moment formulas directly and carries
out every operation in `fractions.Fraction` arithmetic: α, Z, the basis
scaling α^(a+2b+k), and the coefficients (converted from the listed
binary64 literals with `Fraction(float)`, which is exact). There is no
floating-point step in the certificate, so no error analysis beyond the
exact assertion in the program is needed. Runtime is a few seconds.

## Disclosure

Prepared offline from the problem brief in the local clone; no GitHub
calls were made for this iteration (GitHub was rate-limiting), so the
number of competing open pull requests for this problem is unverified.
No upstream proof, PR, or reduction body was read or copied; the trial
function and integral formulas were derived independently as above. The
numerical value Z_c ≈ 0.91102822407 quoted in the brief is consistent
with the bound proved here; this pack does not improve the lower end.
