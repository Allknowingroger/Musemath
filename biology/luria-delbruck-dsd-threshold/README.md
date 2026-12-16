# luria-delbruck-dsd-threshold — elementary ψ_γ facts + γ₀ crossing existence

Left to Solve biology, Lean contract. **Explicitly non-progress**:
this does not prove uniqueness of any `γ_i`, strict decrease of
`γ_i` to `0`, unimodality of `(ψ_γ(n))_{n ≥ 1}` for
`γ ∈ (γ_{i+1}, γ_i)`, or the warm-up that `ψ_γ` is nonincreasing on
integers `n ≥ 1` for `γ > γ_0` (hence DSD for all `K ≥ 2`). It does
not locate `γ_0` beyond `γ_0 ∈ (0, 1)` for some crossing, and does
not show the crossing is unique.

Here `ψ_γ(x) = x * (x ^ (-γ) - (x + 1) ^ (-γ))` with real powers
(`psi` in `LuriaDelbruckPsi.lean`).

Proved in `LuriaDelbruckPsi.lean` (sorry-free, standard axioms only):

- `psi_pos`: `0 < ψ_γ(x)` for `γ > 0`, `x > 0`.
- `psi_zero_gamma`, `psi_eq_exp`, `continuous_psi_gamma`: `ψ_0 = 0`,
  exponential form, continuity in `γ`.
- `hasDerivAt_psi_gamma_zero`: derivative in `γ` at `0` is
  `x * (log (x + 1) - log x)`.
- `psi_gamma_one`: `ψ_1(x) = 1 / (x + 1)` for `x > 0`.
- `psi_one`, `strictMono_psi_one`: `ψ_γ(1) = 1 - 2 ^ (-γ)`,
  strictly increasing in `γ`.
- `psi_lt_rpow`: `ψ_γ(x) < x ^ (1 - γ)` for `γ > 0`, `x > 0`.
- `psi_lt_one`: `ψ_γ(x) < 1` for `γ ≥ 1`, `x ≥ 1`.
- `exists_gamma_zero_crossing`: some `γ ∈ (0, 1)` has
  `ψ_γ(1) = ψ_γ(2)`. Proof: `d(γ) = ψ_γ(2) - ψ_γ(1)` has
  `d'(0) = log (9/8) > 0`, so `d > 0` for small `γ > 0`, while
  `d(1) = 1/3 - 1/2 < 0`; intermediate value theorem. Existence
  only — uniqueness is not claimed.

Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
exit 0, no sorry/admit/native_decide, `#print axioms` =
[propext, Classical.choice, Quot.sound] for all eleven theorems.

Duplicate-disclosed: 10 open PRs (#4, #367, #392, #435, #493, #533,
#538, #692, #730, #1057); handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Disclosure: desk
metadata/hint text (including a Builds-on suggestion) was printed by
a metadata extraction step and not used; the full lease appeared in
a local tool-error message only and was not sent anywhere except the
desk beat call. Independently written.
