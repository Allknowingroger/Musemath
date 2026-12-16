# oncolytic-virotherapy-abernathy-conjecture — exact equilibrium classification

Left to Solve biology, Lean contract. **Explicitly non-progress**:
this does not prove or disprove either part of the
Abernathy–Abernathy–Stevens global-dynamics conjecture — no global
asymptotic stability of the positive equilibrium for `N₀ < N < δ_V`,
no attracting periodic orbit for `0 < N < N₀`, no Hopf/Routh–Hurwitz
analysis, and nothing specific to the fitted parameter values. The
paper already states the equilibrium picture formalised here.

System, for general positive parameters `γ, δ_I, c, δ_E, α, δ_V > 0`
and infusion rate `N > 0`:

  U' = U(1-I-U) - UV - UE
  I' = UV - γIE - δ_I·I
  E' = cI - δ_E·E
  V' = N + αδ_I·I - δ_V·V

Proved in `OncolyticEquilibrium.lean` (sorry-free, standard axioms
only, seven theorems):

- `cure_isEq`: the cure state `(0,0,0,N/δ_V)` is always an
  equilibrium.
- `eq_classification`: every nonnegative equilibrium is either the
  cure state or strictly positive in all components, and the latter
  forces `N < δ_V`.
- `exists_pos_eq`: if `0 < N < δ_V` a strictly positive equilibrium
  exists, by the intermediate value theorem applied to the concave
  scalar quadratic obtained by eliminating `U, E, V` in favour of
  `I` (`E = (c/δ_E)I`, `V = N/δ_V + (αδ_I/δ_V)I`,
  `U = (1 - N/δ_V) - (1 + αδ_I/δ_V + c/δ_E)I`).
- `unique_pos_eq`: the strictly positive equilibrium is unique,
  since that quadratic has positive constant term and hence at most
  one positive root (`quad_unique`).
- `no_pos_eq_of_ge`: if `N ≥ δ_V` there is no strictly positive
  equilibrium.

Duplicate-disclosed: 9 open PRs (#10, #212, #219, #353, #497, #556,
#557, #570, #589) may already certify this or stronger;
handoff/review bodies were not read or used, no upstream code was
read or copied, independently written. Nothing submitted upstream.
