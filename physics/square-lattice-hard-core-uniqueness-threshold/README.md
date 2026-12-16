# Uniqueness threshold of the hard-core lattice gas on ℤ²: [1/3, 26753/5000]

Certified enclosure of λ_u for the hard-core model on ℤ² with
activity λ > 0 (independent sets I weighted by λ^|I|), where
λ_u = sup{λ > 0 : the infinite-volume Gibbs measure is unique for
every activity in (0, λ]}, as defined in the brief.

**Explicitly non-progress.** The brief records progress as a lower
end above 2.538 (Sinclair et al.) or an upper end below 5.3506
(Blanca et al.). The lower end proved here (1/3) is far weaker than
2.538, and the upper end is the brief's explicitly allowed cited
bound, not a new result. Duplicate/crowding status: desk metadata
for physics carries no open-PR count, so crowding is unverified;
handoff/review bodies were not read or used and no upstream code
was read or copied. Independently written.

## Lower end λ_u ≥ 1/3 (Dobrushin uniqueness criterion)

Fix λ > 0. The hard-core specification is nearest-neighbour: the
single-site conditional distribution at a site v, given the
configuration η outside v, is

- δ₀ (v empty almost surely) if some neighbour of v is occupied
  in η;
- Bernoulli(λ/(1+λ)) (v occupied with probability λ/(1+λ)) if no
  neighbour of v is occupied,

since the two allowed values at v then have weights 1 (empty) and
λ (occupied). Every site of ℤ² has exactly 4 neighbours.

Recall Dobrushin's uniqueness criterion: with interdependence
coefficients

  c_{v,w} = sup ‖γ_v(·|η) − γ_v(·|η')‖_TV,

the supremum over configurations η, η' outside v differing only at
w (w ≠ v), if sup_v Σ_w c_{v,w} < 1 then there is at most one
infinite-volume Gibbs measure for the specification (Dobrushin
1968; see e.g. Georgii, *Gibbs Measures and Phase Transitions*,
Theorem 8.7). Existence of Gibbs measures for the hard-core model
at every λ > 0 is standard (compactness), so at most one means
exactly one.

Compute c_{v,w}. If w is not a neighbour of v, γ_v(·|η) does not
depend on η_w, so c_{v,w} = 0. If w is a neighbour of v: if some
other neighbour of v is occupied, both conditionals are δ₀ and the
total-variation distance is 0; otherwise the two conditionals are
δ₀ (w occupied) and Bernoulli(λ/(1+λ)) (w empty), whose
total-variation distance is λ/(1+λ). Hence

  c_{v,w} = λ/(1+λ) for w a neighbour of v, 0 otherwise,

and every row sum is 4λ/(1+λ). The exact identity

  1 − 4λ/(1+λ) = (1 − 3λ)/(1+λ)

shows the row sum is < 1 exactly when λ < 1/3. Therefore the Gibbs
measure is unique for every λ < 1/3. For any a < 1/3, uniqueness
holds at every activity in (0, a], so a belongs to the set whose
supremum defines λ_u, giving λ_u ≥ 1/3. (No claim is made about
uniqueness at λ = 1/3 itself; the supremum bound is what is used.)

## Upper end λ_u ≤ 26753/5000 = 5.3506 (cited)

This is the brief's explicitly allowed known bound λ_u ≤ 5.3506
(Blanca et al.), cited, not proved here. 26753/5000 = 53506/10000
exactly, checked in run.py.

## Verification

run.py performs only exact rational checks: the neighbour count of
ℤ² is 4; the identity 1 − 4λ/(1+λ) = (1 − 3λ)/(1+λ) (so the
Dobrushin row sum is < 1 exactly below λ = 1/3, and equals 1 at
λ = 1/3); the conditional-law case analysis behind
c_{v,w} = λ/(1+λ), enumerated over all neighbour occupancy patterns
at sample rational activities; and 26753/5000 = 5.3506. It prints
the interval [1/3, 26753/5000]. The probabilistic argument above is
the mathematical content; there is no floating-point or Monte
Carlo component and no error term to bound.
