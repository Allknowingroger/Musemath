# g-ip-proximity-delta-minus-1 — non-progress subcases (entry 478)

Own explicit definitions, explicitly non-progress; whether the
integer-programming proximity bound is exactly Δ − 1 is untouched.
No general proximity bound in terms of Δ is proved here.

Proved: an integer point is at proximity 0 from itself; proximity
is monotone in the radius and invariant under integer translation
and negation; perturbing the integer point coordinatewise by at
most m increases the radius by at most m; every real point has an
integer point within coordinatewise distance < 1 by rounding down
(feasibility not preserved); in one dimension a * z ≤ b with a ≥ 1
has an optimal integer z within < 1 of the LP optimum b / a, hence
within a − 1 when a ≥ 2; and from the LP point (1/2, 5) every
integer point with second coordinate at most 4 is at distance at
least 1, the tight Δ = 2 shape.

Side probes (not formalised, prox83_search.py): 12,650 random
small instances (2–3 variables, 2–4 constraints, entries up to 3;
LP optimum vertex by HiGHS, integer optimum by brute force, Δ the
largest absolute entry or 2×2 subdeterminant, at least 1) never
had proximity above Δ − 1; largest proximity 5 at Δ = 10, and
proximity exactly 1 = Δ − 1 at Δ = 2. Distance was measured to
the LP vertex returned, not to the whole optimal face. No
counterexample and no general proof route found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all nine printed
theorems. Early runs proof-script errors only (unknown
Int.ediv_add_mod / Int.mod_nonneg / Int.mod_lt names, deprecated
push_neg, matrix simp form), fixed with no statement change,
those runs' sorryAx not claimed; lake by elan path.

GitHub search of all of GitHub, exact ID/title, metadata only:
0 exact PRs/issues/title/repositories; code search 19 hits,
path/repo only, including upstream statement and several
proofs/ paths for reduction variants
(g-ip-proximity-delta-minus-1.R1.H1, .R1.H2.R1.H1/H2,
.R2.H1, .R2.H2.R1.H1/H2, .R2.H3.R1.H1/H2/H3) — crowded/
duplicate at variant level upstream, no exact-ID proof path.
No bodies/code/diffs read. Musemath-only, nothing upstream.
