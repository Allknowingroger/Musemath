# CS result: chvatal-sankoff-binary (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(improve the certified bounds 0.800198854 < γ ≤ 0.821963 for
the Chvátal–Sankoff constant).  Proved: the
common-subsequence characterisation of LCS length
(attainment and optimality), pointwise append
superadditivity (the mechanism behind superadditivity of
E[Lₙ]), length bounds, monotonicity under sublists,
lcs x x = x.length, reversal invariance, exact small
examples.
Search (double thinking time): exact E[Lₙ] for n ≤ 16 by
bit-parallel LCS with complement/reversal symmetry
(verified against DP at n ≤ 8), ratio E[L₁₆]/16 =
0.723617, far below the certified lower bound; large-n
Monte Carlo (multiword bit-parallel, verified at n = 130)
ratios 0.7950–0.8093 at n = 250–4000; fit
E[Lₙ] ≈ γn - c·n^(1/3) - d to exact values gives
γ ≈ 0.8113.  All uncertified, no bound improved; the
finite-automaton certificate route was not feasible at
bounded scale.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms none / [propext, Quot.sound] /
[propext, Classical.choice, Quot.sound].  Crowding
unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream
(no fork); Musemath entry 434 QUEUED behind 433.
