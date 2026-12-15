# ℓ₁₂ and ℓ₁₄ are suppressors — certified through order 14

**Claim: [14, 14], the certified-through order.** This program certifies
that the ℓ-graphs of orders 12 and 14 are suppressors of selection for
the Birth–death Moran process. Together with the record cited in the
brief (ℓ₆, ℓ₈, ℓ₁₀ proved suppressors by Alcalde Cuesta, González
Sequeiros and Lozano Rojo, 2017), every order 6..14 is then certified,
i.e. N_max ≥ 14 against the brief's record N_max = 10. The interval is
**not** a claim that N_max equals 14 exactly, and it does not settle
whether all ℓ-graphs are suppressors. **Duplicate disclosure:** this is
a crowded problem (10 open PRs at lease time, #21, #23, #27, #97, #162,
#189, #207, #265, #289, #322); open work may already certify these or
larger orders. No upstream code, handoffs or reviews were read or used;
no Builds-on is claimed. The derivation below is independent.

## Method (exact rational function + coefficient positivity)

For ℓ_{2n+2} (n = 5, 6), the Bd chain is lumped by the symmetry
permuting A, permuting B, and swapping (A, a) ↔ (B, b), giving states
(i, j, α, β): mutant counts in A and B and bits for a and b, modulo the
swap — 78 states for n = 5, 105 for n = 6. `run.py` builds the exact
change coefficients of this chain (mutant-reproducer terms carry a
factor r, resident-reproducer terms do not; self-loops and the common
denominator cancel in the harmonic equations) and cross-checks the
reduced chain against the full 2^N-state chain for n = 2 at r = 2, 3, 5,
exactly.

Let Φ(r) be the fixation probability under uniform initialisation,
Φ₀(r) = r^{N−1}(r−1)/(r^N−1) the well-mixed value, and
D(r) = Φ₀(r) − Φ(r). Embedded in `run.py` are integer polynomials U, V
(deg 79/81 for n = 5; deg 107/109 for n = 6) with D(r) = U(r)/V(r).
They were found offline by exact rational interpolation (values D(r) at
integer r from fraction-free Bareiss elimination, coefficients recovered
by CRT over primes plus rational reconstruction), but the program does
not trust that derivation. It re-verifies the identity from the chain:
Φ is a ratio of polynomials of degree ≤ S−2 (Cramer rule on the S−2
interior states, whose equations have entries of degree ≤ 1 in r) and
Φ₀ is a ratio of degree N/N, so D = A/B with deg A, deg B ≤ S−2+N, and
U·B − A·V has degree at most max(deg U, deg V) + S−2+N (169 for n = 5,
226 for n = 6). The program checks D(r)·V(r) = U(r) exactly at one more
integer point than that bound (r = 2..171 resp. r = 2..228, each value
from exact Bareiss elimination), which proves the identity.

Positivity is then coefficient-wise: every coefficient of V is > 0, so
V(r) > 0 for r > 0; U(1+t) has constant coefficient 0 and every other
coefficient > 0 (checked exactly in the program), so U(r) > 0 for
r > 1. Hence D(r) > 0 for all r > 1, i.e. Φ(r) < Φ₀(r): ℓ₁₂ and ℓ₁₄
are suppressors. No floating point is used anywhere; the run takes
about a minute, well inside the 10-minute limit.

## Error analysis

There is no numerical error to bound: every step is exact integer or
rational arithmetic, and each assertion in `run.py` is an exact
identity or sign check. The only cited (not recomputed) input is the
brief's record that ℓ₆, ℓ₈, ℓ₁₀ are suppressors, used solely to phrase
the conclusion as "certified through order 14"; the new content —
ℓ₁₂ and ℓ₁₄ — is proved by the program alone.
