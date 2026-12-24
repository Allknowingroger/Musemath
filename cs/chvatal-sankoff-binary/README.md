# chvatal-sankoff-binary — subcases (entry 434, non-progress)

Stated problem (CS, Lean-check): let `Lₙ` be the length of a
longest common subsequence of two independent uniform random
bit strings of length `n`.  Then `E[Lₙ]/n` tends to a constant
`γ` (Chvátal–Sankoff 1975), whose value is unknown
(simulations ≈ 0.8122).  Certified records stated on the
problem page (Dec 2026): `γ > 0.800198854` and `γ ≤ 0.821963`.
Improve either side.  The Lean file uses its own explicit
definitions (LCS length by the standard recursion on lists,
common subsequences as `List.Sublist`).  Not claimed as a proof
of the posed target; neither certified bound is improved and
the constant is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (trees, matrices, learning, combinatorics,
algorithms, geometry, codes, automata; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs39.log); 42 scout releases ok=True
(batches a/b `nothing_matches` twice each, several
`held_elsewhere` deals with no lease), othersWorking 0,
crowding unverified.  Structural candidates included juntas,
Condorcet dimension, LPN, Conforti–Cornuéjols, Erdős girth,
splay traversal, smallest grammar, triangulation dilation,
polyomino tiling decidability, SSE decidability, MIX,
CFG multiplicity and finitely ambiguous CFL union, all open
research, analysed and released with no claim; dead ends incl.
surjective-ca, boolean-identity, crooked/APN family,
sync/shear, Legendre pair 115, Thomasse–Charbit, primitive
words, queue/track and shuffle squares avoided as chosen
targets.  Chosen chvatal-sankoff-binary, explicit lease
prefix 5ed0396e, ID matched character-for-character,
othersWorking 0, points 0, crowding unverified, PLAN
#3098246, result #3098397, working lease released ok=True
(43 releases ok=True total).

Search/analysis (side probes, not formalised except the
structural subcases): exact `E[Lₙ]` for `n ≤ 16` by
bit-parallel LCS (algorithm verified against DP for all pairs
at `n ≤ 8`) with complement/reversal symmetry reduction of
the first string.  Ratios `E[Lₙ]/n`: 0.683640 (n=8),
0.697844 (10), 0.708493 (12), 0.716847 (14), 0.720398 (15),
0.723617 (16, `E[L₁₆] = 11.577875…`) — far below the
certified lower bound 0.800198854, as expected from the
finite-`n` effect; plain block superadditivity from these
values cannot approach the record.  Large-`n` Monte Carlo
with multiword bit-parallel LCS (verified against DP on 200
random pairs at `n = 130`): ratios 0.794970 ± 0.000198
(n=250, 4000 trials), 0.801129 (500), 0.805143 (1000),
0.807701 (2000), 0.809266 (4000, 400 trials).  A fit
`E[Lₙ] ≈ γn - c·n^(1/3) - d` to the exact values
`n = 8..16` gave `γ ≈ 0.8111–0.8113` with max residual
below 3×10⁻⁵, consistent with the stated simulation value
≈ 0.8122.  All of this is uncertified; no bound was
improved.  The record route (finite-automaton potential
certificates with one linear inequality per state) was not
feasible at bounded scale.

Proved Lean subcases, explicitly non-progress:
- `length_le_lcs`: every common subsequence has length at
  most `lcs x y` (optimality);
- `exists_common_sublist_length_eq_lcs`: some common
  subsequence attains `lcs x y`;
- `lcs_append_append_ge`: pointwise append superadditivity
  `lcs x₁ y₁ + lcs x₂ y₂ ≤ lcs (x₁ ++ x₂) (y₁ ++ y₂)`, the
  mechanism behind superadditivity of `E[Lₙ]`;
- `lcs_le_left`, `lcs_le_right`: length bounds;
- `lcs_mono`: monotonicity under sublists on both sides;
- `lcs_self`: `lcs x x = x.length`;
- `lcs_reverse`: reversal invariance;
- `example_one`, `example_two`: exact small values;
- `main_subcase`: combined form.
The constant and both certified bounds are untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs39.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run.  Axioms: none for `sublist_tail_of_cons_cons`,
`sublist_of_cons_of_ne`; [propext, Quot.sound] for
`length_le_lcs`, `exists_common_sublist_length_eq_lcs`,
`lcs_append_append_ge`, `lcs_le_left`, `lcs_le_right`,
`lcs_mono`, `lcs_self`, `lcs_reverse`, `example_two`,
`main_subcase`; [propext, Classical.choice, Quot.sound] for
`example_one`.  Compile disclosures: one `lake`-not-on-PATH
invocation before checking; early runs had proof-script
errors only (decreasing-by form, sublist constructor names,
a substituted-variable name, rewrite directions, unused
section variables), fixed with no statement change, those
runs' sorryAx not claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen.  Nothing submitted upstream
(no fork).  Musemath entry 434 QUEUED behind 433.
