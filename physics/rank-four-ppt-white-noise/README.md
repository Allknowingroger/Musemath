# Rank-four three-qubit PPT white noise — explicit example

Explicitly non-progress Lean subcase of `rank-four-ppt-white-noise`.
Whether every rank-four three-qubit PPT state becomes fully separable
at white-noise level λ₀ = 1 − 1/√2 is untouched.

The state ρ diagonal in the computational basis with weight 1/4 on the
four even-parity basis states 000, 011, 101, 110 (0 elsewhere) is
proved positive semidefinite, Hermitian, trace one, and rank exactly
four (`rho_rank`). Each partial transpose (all three cuts) fixes ρ,
so ρ is PPT across all three cuts (`rho_ppt`). ρ is the explicit
convex combination of computational product-basis projectors with
weights w (`rho_separable_form`, `w_nonneg`, `w_sum`). The white-noise
mixture (1−λ₀)ρ + (λ₀/8)I — i.e. (1−λ₀)ρ + λ₀I₈/8 — is the explicit
convex combination of the eight product-basis projectors with weights
mixW (`mixture_separable_form`, `mixW_nonneg`, `mixW_sum`), hence
fully separable for this state.

Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` exit 0, no
sorry/admit/native_decide, #print axioms standard only
[propext, Classical.choice, Quot.sound]. One Lean file, no claim.json.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease. Handoff/review bodies not read or used; no
upstream code read or copied; independently written. Nothing
submitted upstream (Musemath entry 183 queued behind 160–182).
