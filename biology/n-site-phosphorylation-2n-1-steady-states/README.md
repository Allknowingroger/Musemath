# n-site phosphorylation, n = 5: exactly 5 nondegenerate positive steady states (non-progress)

**Claim:** `[5, 5]` — the explicit instance below has exactly 5
nondegenerate positive steady states in one stoichiometric compatibility
class. This is **explicitly non-progress**: 5 = 2⌊5/2⌋+1 is already
established for n = 5 in the literature cited by the brief; progress
requires ≥ 8 and the target is 9 = 2n−1. Duplicate-disclosed: 8 open
pull requests exist on this problem and may already certify more.
Handoff/review bodies were not read or used; no upstream code was read
or copied. The instance was found by the author's own numeric random
search over the coefficient space below (about 30,000 samples, none
exceeding 5 steady states; heuristic only, nothing claimed from the
search), then rounded to the exact decimals stated here and certified
exactly.

## The instance

n = 5. Reactions, for i = 0..4:
S_i + E ⇌ ES_i → S_{i+1} + E and S_{i+1} + F ⇌ FS_{i+1} → S_i + F,
with rate constants (a_i, b_i, c_i) for association/dissociation/
catalysis on the kinase side and (d_i, e_i, f_i) on the phosphatase
side, derived exactly in `run.py` from three positive-coefficient
polynomials

- A(t) = 0.5706 + 0.9547 t + 0.8278 t² + 0.5363 t³ + 1.284 t⁴
- B(t) = 0.01028 t + 0.7284 t² + 2.498 t³ + 0.1429 t⁴ + 1.308 t⁵
- C(t) = 0.04983 + 0.8483 t + 0.4079 t² + 37.56 t³ + 10.38 t⁴ + 8.307 t⁵

(all decimals exact rationals) via G_i = C_i,
α_i = A_i/G_i, β_i = B_{i+1}/G_{i+1}, γ_i = G_{i+1}/G_i, and
c_i = b_i = e_i = 1, a_i = 2α_i, f_i = α_i/(γ_i β_i),
d_i = β_i(1 + f_i). Then α_i = a_i/(b_i+c_i), β_i = d_i/(e_i+f_i),
γ_i = c_iα_i/(f_iβ_i), all rate constants positive rationals
(`run.py` asserts these identities exactly). Totals:
E_tot = F_tot = 1, S_tot = 60000.

## Parametrization (bijection)

At any positive steady state, the complex equations give
ES_i = α_i S_i E and FS_{i+1} = β_i S_{i+1} F. The substrate cut
between levels ≤ i and > i has zero net flux, so
c_i ES_i = f_i FS_{i+1}, i.e. S_{i+1} = γ_i (E/F) S_i. Writing
t = E/F > 0 and s = S_0 > 0 gives S_i = s G_i t^i,
ES_i = α_i s G_i t^i E, FS_{i+1} = β_i s G_{i+1} t^{i+1} F.
The conservation laws become

- E (1 + sA(t)) = 1,  F (1 + sB(t)) = 1,  E = tF,
- S_tot = sC(t) + sA(t)/(1+sA(t)) + sB(t)/(1+sB(t)) =: H(t).

From the first three, s = (t−1)/(B(t) − tA(t)); substituting and using
1 + sA = (B−A)/(B−tA) and 1 + sB = t(B−A)/(B−tA) gives
H(t) − 60000 = P(t) / (t (B(t)−A(t)) (B(t)−tA(t))) where P is the
degree-12 polynomial constructed in `run.py`. Conversely, every
t > 0 with P(t) = 0 and s = (t−1)/(B(t)−tA(t)) > 0 yields, by the
formulas above with E = 1/(1+sA(t)), F = E/t, a positive steady state
with the stated totals (all concentrations are then manifestly > 0,
and the complex/flux/conservation equations hold by construction;
P(t) = 0 is exactly the S_tot equation since the denominator is
nonzero at such a root: B−tA = 0 or B−A = 0 with t > 0, t ≠ 1 would
force P(t) = t(t−1)²C(t)A(t) > 0 resp. P(t) = −(t−1)²A(t)(tA(t)+B(t))
< 0, and P(1) ≠ 0 is asserted). So positive steady states in the class
are in bijection with roots t > 0 of P with s > 0.

## Nondegeneracy

The Jacobian kernel at a positive steady state is exactly
3-dimensional: the ES/FS rows give dES_i = α_i(E dS_i + S_i dE) and
dFS_{i+1} = β_i(F dS_{i+1} + S_{i+1} dF); the E and F rows then vanish
identically; the S rows reduce to φ_{i−1} − φ_i = 0 (φ_i =
c_i dES_i − f_i dFS_{i+1}, with the end rows giving φ_0 = φ_4 = 0),
so all φ_i = 0, which is the recursion
dS_{i+1} = γ_i t dS_i + γ_i t S_i (dE/E − dF/F). Hence kernel vectors
are parametrized by (dS_0, dE, dF), i.e. by the tangent space of the
parametrization above. A kernel vector lies in the compatibility-class
tangent space iff it annihilates the three totals; the E_tot/F_tot
level curve is parametrized by t with dt ≠ 0 on any nonzero such
vector (dt = 0 would force ds = 0 since A(t) ≠ B(t) at the root, then
dE = dF = 0), and along it dS_tot = H′(t) dt. Since
H′(t) = P′(t)/(t(B−A)(B−tA)) at a root, the restricted Jacobian is
nonsingular iff P′(t) ≠ 0, i.e. iff the root is simple.

## Exact verification (`run.py`, stdlib only, exact rationals)

`run.py` asserts the rate-constant identities and positivity, builds P
exactly, asserts gcd(P, P′) is constant (P squarefree, so every root
is simple, hence every steady state above is nondegenerate), and
isolates all positive roots of P by Sturm sequences with rational
bisection, determining the sign of s = (t−1)/(B−tA) on each isolating
interval. Result: 6 positive roots, exactly 5 with s > 0 (the sixth,
t ∈ (0.878, 0.941), has s < 0 and is not a positive steady state).
Hence exactly 5 nondegenerate positive steady states, interval
`[5, 5]`. No floating point is used in the certification; floats are
printed only as interval labels.
