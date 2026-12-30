# monotone-circuit-truly-exponential — non-progress subcases (entry 548)

Own explicit definitions, explicitly non-progress; whether an
explicit monotone function needs monotone circuits of size
`2 ^ Ω(n)` is untouched. No lower bound and no small circuit
is given. Catalogue known: `2 ^ (n ^ (1/2 - o(1)))` for an
explicit function, `2 ^ Ω(√n)` via lifting, `2 ^ Ω(n)` only
for monotone formulas and conditionally.

Proved: upward-closed families are closed under union
(`upward_union`) and intersection (`upward_inter`); empty
true forces all true (`all_of_empty_mem`) and full false
forces all false (`none_of_univ_not_mem`); principal
up-sets (`upward_principal`) and threshold families
(`upward_threshold`) are upward closed, deleting an element
from a threshold-sized set leaves the family
(`not_threshold_erase`); minimal true sets are
incomparable (`minimal_antichain`,
`minimal_not_strict_subset`); constants, projections, AND,
OR, restriction and composition preserve monotonicity of
Boolean functions (`monotone_const`, `monotone_proj`,
`monotone_and`, `monotone_or`, `monotone_restrict`,
`monotone_comp`); scale arithmetic `2 ^ (2 * m) < 2 ^ (m ^ 2)`
for `m ≥ 3` (`pow_two_lt_pow_sq`); `main_subcase` combines
the upward-closure facts.

GitHub all-search exact ID/title metadata only:
review-crowded at exact-ID level — one upstream open review
issue title claiming the bound proved in an external note
with a merged credited port was seen, title only, disclosed,
no body read, nothing used; all-GitHub 0, exact-title 0,
repositories 0, code 9 hits path/repo only, no `proofs/`
path, no proof on main by path metadata. Musemath-only
regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms standard subsets as
printed in the Lean file.
