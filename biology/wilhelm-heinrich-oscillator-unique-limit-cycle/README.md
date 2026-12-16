# Wilhelm–Heinrich oscillator: exact Hopf first Lyapunov coefficient at κ=(3,1,1,1,1) — certified, explicitly non-progress

## What is certified

For the Wilhelm–Heinrich system
x′=(κ₁−κ₄)x−κ₂xy, y′=κ₅z−κ₃y, z′=κ₄x−κ₅z
at the rational Hopf point κ=(3,1,1,1,1) (so a:=κ₁−κ₄=2=κ₃+κ₅), the
first Lyapunov coefficient is exactly

**l₁ = −1/80**,

under the explicit normalisation q=(1, −i/2, (1−i)/2), Jq=iq,
p the adjoint eigenvector with ⟨p,q⟩=1, in Kuznetsov's multilinear-form
formula. (l₁ scales with |q|² if q is rescaled; the sign does not.)
The claimed interval [−1/80, −1/80] encloses this l₁ value. It does
**not** enclose, bound, or say anything about the maximum number of
periodic orbits.

## Method / error analysis

No floating point and no truncation anywhere: `run.py` uses exact
Gaussian-rational arithmetic (`fractions.Fraction` pairs) throughout.
It verifies, by assertion, each step a reader needs:

- equilibrium (2,2,2) and the shifted form u′=Ju+(−u₁u₂,0,0) with
  J=[[0,−2,0],[0,−1,1],[1,0,−1]], checked against the original field
  at rational sample points (the identity is polynomial of degree ≤2,
  and the samples plus the displayed algebra pin it; the README reader
  can also expand by hand: x′=2x−xy at x=2+u₁, y=2+u₂ gives
  −2u₂−u₁u₂ exactly);
- Jq=iq and Jᵀp=−ip for the stated q, p, and ⟨p,q⟩=1 (so ±i are
  eigenvalues, ω=1; the third eigenvalue is −2 from trace −2);
- the quadratic multilinear form B(u,v)=(−(u₁v₂+u₂v₁),0,0), C=0;
- exact Gaussian-rational linear solves for J⁻¹B(q,q̄) (which is 0,
  since B(q,q̄)=0 exactly) and (2iI−J)⁻¹B(q,q), each solve verified by
  multiplying back;
- l₁=(1/2)Re[−2⟨p,B(q,J⁻¹B(q,q̄))⟩+⟨p,B(q̄,(2iI−J)⁻¹B(q,q))⟩]=−1/80;
- transversality: for general a the characteristic polynomial at the
  equilibrium (a,a,a) is λ³+2λ²+λ+a, so dλ/da=−1/(3λ²+4λ+1), which
  at λ=i equals (2+4i)/20, real part 1/10>0, checked exactly.

Since l₁<0 and the crossing speed is positive, the Hopf bifurcation
at a=2 is supercritical: for κ₁ slightly above 3 a small stable limit
cycle bifurcates into the positive orthant, and no small-amplitude
cycle bifurcates for κ₁ slightly below 3. Corroboration only (not
part of the certificate): RK4 simulation at a=2.004/2.001 settled on
small cycles of x-amplitude ≈0.377/0.184 versus the normal-form
prediction √(32(a−2))≈0.358/0.179, and decayed at a=1.999.

## Non-progress disclosure

This is **not progress** on the problem. The brief already records
that the Hopf bifurcation is supercritical and that a stable limit
cycle exists for κ₁−κ₄>κ₃+κ₅; uniqueness / the maximum number of
periodic orbits remains open and is untouched here. The contribution
is only the exact rational l₁ value at one parameter point, as a
certified, honestly labelled non-progress enclosure. Six open PRs on
this problem may already certify this or stronger results;
handoff/review bodies were not read or used, and no upstream code was
read or copied. Work is independent.
