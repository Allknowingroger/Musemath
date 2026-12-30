# g-knyazev-argentati-sine — non-progress subcases (entry 555)

Own explicit definitions, explicitly non-progress; the posed
question — whether changes in Ritz values are bounded by sines of
the principal angles times the spectral spread, catalogue known
true with the angle itself in place of its sine (Massey et al.),
the squared-sine version for an invariant subspace proved in
Dec 2026, the general sine version open — is untouched. No proof
and no counterexample is given.

Proved: a Rayleigh quotient written as a convex combination of
eigenvalues lies between their extremes (`convex_mem`); two
values in an interval differ by at most its length, the spread
bound (`abs_sub_le_spread`, `spread_nonneg`); for an angle in
`[0, π/2]`, `sin θ ^ 2 ≤ sin θ ≤ θ` (`sin_sq_le_sin`,
`sin_le_angle`), so a squared-sine bound implies the sine bound,
which implies the angle bound, at any nonnegative spread
(`bound_sin_of_sq`, `bound_angle_of_sin`); a zero angle forces
equality under the sine bound (`eq_of_angle_zero`); the exact
two-by-two case `diag(1, -1)` tilted by `sin θ = s` has Ritz
value `1 - 2s^2` and difference `2s^2 = spread * s^2`
(`two_by_two_exact`, `two_by_two_sin_bound`);
`sin θ ^ 2 = 1 - cos θ ^ 2` (`sin_sq_eq`); shifting every value
by a constant shifts a convex combination by the same constant
and leaves the spread unchanged (`convex_shift`, `spread_shift`,
`spread_smul`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 25 hits, path/repo only, including the upstream
statement path, dossier/data/atlas mirrors, and an external
repository with proof-named paths for this problem (paths only
seen, disclosed; no bodies/code/diffs/handoffs read, nothing
copied or used), no `proofs/` path on upstream main. Verdict:
crowded externally at path level, no exact-ID issue and no proof
on upstream main by path metadata. Musemath-only regardless.
Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all fifteen printed theorems.
