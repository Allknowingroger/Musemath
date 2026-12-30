# buffered-m-curve-degree-four — non-progress subcases (entry 611)

Left to Solve chemistry iteration 21 (algebraic limit cycles / CRN
chaos cluster, user steer 2026-12-30). Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (a
quartic with four ovals and all boundary coefficients positive;
catalogue metadata: impossible in degree 2, possible in degree 3,
the known four-oval quartic has negative coefficients at `x³y` and
`xy³`, so it does not qualify), which is untouched. Two-layer
status caveat: this is a File entry with checker not ready, so it
cannot be settled on the desk; a verified Lean subcase is not a
settlement of the posed chemistry problem, and "proof accepted ·
statement being verified" elsewhere in the cluster is not settled
chemistry either.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--20 done/dropped
problems. Disclosure: the catalogue `known` field for the
degree-6 sibling entry, printed during cluster scouting, contains
an explicit degree-4 four-oval formula; it was not used or copied
-- the four-well shadow below is the standard
`((x-2)²-1)² + ((y-2)²-1)² - 1/2` and the two-well example was
found by the search below and rounded.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 5 hits, path/repo only, none with the
exact ID in path or repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main
by path metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`oval21_search.py`, `oval21b_search.py`,
`oval21c_search.py`, `oval21d_search.py`): buffered quartics have
only three coefficients that can be negative (the interior
`c₁₁, c₂₁, c₁₂` of 15 monomials, 12 boundary). Random buffered
quartics (4,000 symmetric, 20,000 general, grid topology of the
negative region in the positive quadrant) never showed more than
one negative component. Differential evolution for two separated
wells at `(1,3)` and `(3,1)` succeeded: the rounded example
`52 + (1/100)(boundary monomials) - 15xy(x+y) + 13x²y²` has two
negative components on the grid and is proved in Lean to be
negative at both centres with the diagonal a positive barrier.
Differential evolution for four wells at two scales
`(0.35,1.05), (1.05,0.35), (2.2,5), (5,2.2)` failed on all four
seeds (centres stayed positive, one negative component). No
four-oval buffered quartic and no impossibility proof found.

Proved in `BufferedQuarticSubcases.lean`: Harnack values
`M(2)=M(3)=1`, `M(4)=4`, `M(6)=11`; a buffered quartic (own
definition: all twelve Newton-triangle boundary coefficients
positive) is strictly positive on both positive axes and its
leading homogeneous part is strictly positive in positive
directions; if the three interior coefficients are nonnegative it
is positive throughout the positive quadrant, so a negative value
there forces an interior coefficient negative; a quartic with
`a₀,a₁,a₄ > 0`, or with `a₀,a₃,a₄ > 0`, has no three distinct
positive roots (elementary factorisation argument, no Descartes
appeal); consequently no ray from the origin, no vertical line
`x = x₀ > 0`, and no horizontal line `y = y₀ > 0` meets a buffered
quartic in three distinct positive-quadrant points -- so distinct
negative regions there have disjoint `x`-projections, disjoint
`y`-projections, and lie on distinct rays; the explicit two-well
buffered example above (negative at `(1,3)` and `(3,1)`, positive
on the whole diagonal); the standard four-well shadow (negative
at four centres, positive at a saddle) whose axis expansion
`x⁴ - 8x³ + 22x² - 24x + 35/2` shows it is not buffered;
coefficient count `15 = 12 + 3`; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem21.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-two
printed theorems. Early run proof-script errors only (positivity
on axis evaluations, a shadowed hypothesis name, deprecated
`push_neg`, noncomputable definitions), fixed with no statement
weakening, that run's sorryAx not claimed; lake by elan path from
the main snapshot.
Entry 611 QUEUED behind 610, no posting/card attempted; nothing
upstream. Next entry 612.
