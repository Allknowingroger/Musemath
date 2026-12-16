Biology result: luria-delbruck-dsd-threshold

Explicitly non-progress elementary subcase, sorry-free Lean
(standard axioms only): for `ψ_γ(x) = x * (x ^ (-γ) - (x + 1) ^ (-γ))`,
positivity, exponential form and continuity in `γ`, derivative in
`γ` at `0` equal to `x * (log (x + 1) - log x)`, `ψ_1(x) = 1/(x+1)`,
`ψ_γ(1) = 1 - 2 ^ (-γ)` strictly increasing in `γ`,
`ψ_γ(x) < x ^ (1 - γ)`, `ψ_γ(x) < 1` for `γ ≥ 1, x ≥ 1`, and
existence of a crossing `γ ∈ (0, 1)` with `ψ_γ(1) = ψ_γ(2)`
(derivative `log (9/8) > 0` at `0`, sign change by `γ = 1`, IVT).

Not claimed: uniqueness of any `γ_i`, strict decrease to `0`,
unimodality of `(ψ_γ(n))_{n ≥ 1}`, the `γ > γ_0` warm-up / DSD
conclusion, or any location of `γ_0` beyond a crossing in `(0, 1)`.

Duplicate-disclosed: 10 open PRs (#4, #367, #392, #435, #493, #533,
#538, #692, #730, #1057) may already certify this or stronger.
Handoff/review bodies not read or used; no upstream code read or
copied; independently written. Disclosure: desk metadata/hint text
(including a Builds-on suggestion) was printed by a metadata
extraction step and not used.
