# chem-chaos-six-terms-few-quadratic — non-progress subcases (entry 614)

Left to Solve chemistry iteration 24 (algebraic limit cycles / CRN
chaos cluster, user steer 2026-12-30). Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem
(whether six-term chemical systems with only two or three
quadratic terms can be chaotic), which is untouched. Two-layer
status caveat: a verified Lean subcase is not a settlement of the
posed chemistry problem, "proof accepted · statement being
verified" elsewhere in the cluster is not settled chemistry, and
File entries in the cluster whose checker is not ready cannot be
settled on the desk. Chaos-definition audit: no definition of
chaos from the brief was extracted; sensitive dependence, Devaney
chaos and a positive Lyapunov exponent are different formal
targets, and none is settled here.

Scouting: chosen chem-chaos-six-terms-few-quadratic from stored
catalogue ID/title metadata (known fields not printed), avoiding
chem1--23 done/dropped. Explicit desk attempts for the File
candidates chem-chaos-proof-cs16 and
two-separate-limit-cycles-seven-reactions and for the chosen
problem all returned HTTP 503 unparseable responses, no lease
identifier saved (leaseschem24.log); dealing stopped, so no
working lease, PLAN/result notes, or release were possible, and
the File candidates' not_available status was not re-confirmed
this iteration. Disclosure: a catalogue `known` field seen in an
earlier iteration contains an explicit degree-4 formula for a
sibling entry; it was not used or copied.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 1 result, 0 exact matches; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 12 hits,
path/repo only, exact-ID paths being the upstream statement path
and a dossier mirror, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main
by path metadata; Musemath-only regardless. Dropped crowded
cluster candidates on metadata only:
chem-chaos-needs-unstable-equilibrium and
chem-chaos-fewest-reactions (exact-ID review titles seen, titles
only, nothing read or used). No bodies/code/diffs/handoffs read
or used, no rate limit hit.

Deep search (`chaos24_search.py`): random boundary-invariant
six-term systems (negative terms contain the equation's own
variable), 4000 trials each with two and with three quadratic
terms, RK4 to T=60. Bounded: 348/4000 (two quadratic) and
435/4000 (three quadratic); the rest blew up or exited. Median
finite-time Lyapunov estimate about 0 in both cases; maxima
0.103 and 0.070 occurred at large norm (final states of norm
about 39 and 44), i.e. transients, not bounded attractors.
Template search (`chaos24b_search.py`): 6000 random
field6 systems with nonnegative quadratic coefficients, 1727
bounded within norm 20 to T=60, median Lyapunov estimate -0.58,
maximum 0.097. A longer follow-up of that best candidate
(`chaos24c_search.py`) overflowed/blow-up with no x-maxima and a
rerun timed out at 100s with no output; it is not claimed as a
chaotic example. No chaotic example and no impossibility proof
found.

Proved in `SixTermsSubcases.lean`: six-term template
`(a x0 + b x1 x2, c x1 + d x2 x0, e x2 + f x0 x1)` vanishes at
zero; boundary nonnegativity when quadratic coefficients are
nonnegative; coordinate axes invariant; energy identity with
cubic coefficient exactly `b + d + f`; equilibrium necessary
condition; unique equilibrium (origin) when linear coefficients
are all strictly negative, or all strictly positive, and
`b + d + f = 0`; energy derivative along solutions and decay
bound under negative linear coefficients with vanishing cubic
coefficient; constant-divergence volume factor and its being
below one for negative divergence at positive time;
two-quadratic energy shadow; term-count pigeonhole and
quadratic/affine split; monomial slots 10/6/30; negative term
containing the own variable vanishes on that face;
chaos-definition audit predicates (Devaney implies sensitive;
positive Lyapunov exponent predicate); scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem24.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for eighteen printed
theorems, `[propext, Quot.sound]` for `quadratic_affine_split`,
and none for `monomial_slots` and `scale_window`. Early run
proof-script errors only (positivity/association forms,
`pow_eq_zero` name, coordinate-derivative instance mismatch
fixed by componentwise solution definition, congruence tactic
forms), fixed with no statement weakening, those runs' sorryAx
not claimed; lake by elan path from the main snapshot.
Entry 614 QUEUED behind 613, no posting/card attempted; nothing
upstream. Next entry 615.
