# g-flip-maxcut-smoothed-poly — non-progress subcases (entry 476)

Own explicit definitions, explicitly non-progress; whether
FLIP local search for Max-Cut has polynomial smoothed
complexity on general graphs is untouched. No smoothed
upper or lower bound is given here, and the smoothed
perturbation model is not formalised.

Proved: flip-gain identity (flipping v changes ordered cut
weight by exactly twice the gain at v, symmetric weights);
positive-gain flip strictly increases the cut; gain at v
negates after flipping v; complementing preserves the cut;
cut nonnegative and at most total ordered weight for
nonnegative weights; sum of gains equals total minus twice
the cut; a local optimum has cut at least half the total
ordered weight; a local optimum always exists; a run of
flips each gaining at least ε raises the cut by 2ε per step
(length bounded by total over 2ε).

Side probes (not formalised): smoothed FLIP step counts,
base weights in {0,1} perturbed by up to φ ∈ {1, 0.1, 0.01},
complete and density-0.2 graphs, n = 20/40/80, 60 trials
each. Best-improvement max 46 steps and random-choice max
77 at n = 80; worst-improvement max 721 (n = 80, φ = 1,
complete), means up to 542.9. Exact longest improving paths
for random complete graphs, weights in {0,1,2,3}: 9/11/14/16
at n = 5/6/7/8. No super-polynomial smoothed family and no
polynomial upper-bound argument found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all nine
printed theorems. Early runs proof-script errors only
(subst-eliminated identifier, mem_erase form, unused simp
arguments, deprecated push_neg), fixed with no statement
change; those runs' sorryAx not claimed; lake by elan path.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/title/repositories, code 8 hits
path/repo (data/catalogue/atlas mirrors), no proofs/ path —
non-duplicate, not crowded by exact search. No
bodies/code/diffs read. Musemath-only, nothing upstream.
