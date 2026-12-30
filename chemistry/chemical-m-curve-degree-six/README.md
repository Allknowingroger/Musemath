# chemical-m-curve-degree-six — non-progress subcases (entry 612)

Left to Solve chemistry iteration 22 (algebraic limit cycles / CRN
chaos cluster, user steer 2026-12-30). Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (a
degree-6 chemical curve with eleven ovals), which is untouched.
Two-layer status caveat: this is a File entry with checker not
ready, so it cannot be settled on the desk; a verified Lean
subcase is not a settlement of the posed chemistry problem, and
"proof accepted · statement being verified" elsewhere in the
cluster is not settled chemistry either.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue ID/title
metadata (known fields not printed this iteration), avoiding the
chem1--21 done/dropped problems. Disclosure: a catalogue `known`
field for this entry was seen in an earlier iteration to contain
an explicit degree-4 formula; it was not used or copied.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 1 result, 0 exact matches; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5 hits,
path/repo only, none with the exact ID in path or repository, no
`proofs/` path. Verdict: **non-duplicate, not crowded by exact
search**, no proof on main by path metadata; Musemath-only
regardless. No bodies/code/diffs/handoffs read or used, no rate
limit hit.

Deep search (`oval22_search.py` to `oval22h_search.py`): a
buffered sextic (own definition: all eighteen Newton-triangle
boundary coefficients positive, ten interior coefficients
unrestricted, of 28 monomials) was searched for many negative
components in the positive quadrant, as an oval shadow. Random
buffered sextics (3,000 general, 3,000 symmetric, boundary
coefficients 1) never showed more than one negative component on
a log grid. A differential-evolution run for nine wells timed out
at 280s with no output and was replaced. Linear programming
(coefficients are linear in the sign constraints at target wells
and grid barriers) found four separated wells: maximising the
margin at `(3/5, 3/5)`, `(3/5, 17/10)`, `(17/10, 3/5)`,
`(17/10, 17/10)` subject to barrier constraints, then rounding
coefficients to tenths, gives an explicit buffered sextic with
four negative components on the log grid, proved in Lean to be
negative at the four centres and positive at the centre and
separator points. LP attempts at six, nine and eleven wells
(random and grid layouts, with and without separating-line
coefficient constraints) never produced a verified example with
more than four components; several positive-margin LP solutions
merged into fewer components between barrier grid points, and
separating-line coefficient-sum constraints made the margin
negative. A product-of-quartic-and-quadratic search (200,000
trials) found no three-well example. No eleven-oval curve and no
impossibility proof found.

Proved in `ChemicalSexticSubcases.lean`: Harnack values
`M(2)=M(3)=1`, `M(4)=4`, `M(6)=11`, `M(8)=22`; a buffered sextic
is strictly positive on both positive axes and its leading
homogeneous part is strictly positive in positive directions; if
the ten interior coefficients are nonnegative it is positive
throughout the positive quadrant, so a negative value there
forces an interior coefficient negative; coefficient relations
forced by five distinct roots of a sextic
(`a₀ = -(∏ rᵢ)(a₅ + a₆ ∑ rᵢ)` and
`a₁ = e₄(a₅ + a₆ ∑ rᵢ) - (∏ rᵢ)a₆`, by subtracting
`(∏ (X - rᵢ))(a₆X + a₅ + a₆∑ rᵢ)` and using that a polynomial
of degree at most four with five distinct roots is zero);
consequently a sextic with `a₀, a₅, a₆ > 0`, or with
`a₀, a₁, a₆ > 0`, has no five distinct positive roots, and no
ray from the origin, no vertical line `x = x₀ > 0`, and no
horizontal line `y = y₀ > 0` meets a buffered sextic in five
distinct positive-quadrant points; the explicit four-well
buffered sextic above (negative at four centres, positive at
separator points); coefficient count `28 = 18 + 10`; scale
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem22.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for sixteen printed
theorems and `[propext]` for `coefficient_count`. Early run
proof-script errors only (deprecated `push_neg`, a
`natDegree_mul_le` argument, `interval_cases` without an upper
bound, an unknown `coeff_pow` name, unspecified middle
coefficients in the ray/vertical/horizontal applications, a
missing `noncomputable` marker), fixed with no statement
weakening, that run's sorryAx not claimed; lake by elan path from
the main snapshot.
Entry 612 QUEUED behind 611, no posting/card attempted; nothing
upstream. Next entry 613.
