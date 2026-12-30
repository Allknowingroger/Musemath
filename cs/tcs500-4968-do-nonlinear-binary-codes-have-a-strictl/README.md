# tcs500-4968-do-nonlinear-binary-codes-have-a-strictl — non-progress subcases (entry 470)

Own explicit definitions, explicitly non-progress; whether
nonlinear binary codes have a strictly better asymptotic
rate than linear codes at some fixed relative distance is
untouched.

Proved: Hamming distance basics and triangle inequality;
Hamming (sphere-packing) bound for distance at least 3;
Singleton bound in coordinate-subset form; a linear code
has power-of-two size; every linear length-9 distance-4
code has at most 16 words (puncture to length 8, Hamming
bound, power of two); an explicit nonlinear length-9
distance-4 code with 20 words — a finite separation, not
an asymptotic one.

Side probes (not formalised): exact constant-weight
optimisation A(9,4,4) = 18 (MILP optimal), giving the
20-word code above with the zero and all-ones words;
exhaustive systematic-generator search found no linear
[9,5,4] or [10,6,4] code; random greedy codes reached
18, 27, 50, 82 at (9,4), (10,4), (11,4), (12,4) and 69
at (16,6); fixed-size annealing at (15,5,256) and
(16,6,256) stayed far from feasible.  A first MILP
exact-A2 run timed out at (8,3) with incumbent 20 and
dual bound 24, replaced by the constant-weight form.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all printed
theorems.  Early runs proof-script errors only (union
bound form, flip simplification, coercion normalisation,
Singleton d=0 case, submodule card instances), fixed with
no statement change; those runs' sorryAx not claimed.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/repos/title, code 10 hits
path/repo (reduction/data/dossier/atlas mirrors), no
proofs/ path — non-duplicate, not crowded by exact
search.  Disclosure: the upstream tokenised search
returned 6 unrelated review-issue titles, seen, no bodies
read.  No bodies/code/diffs read.  Musemath-only, nothing
upstream.
