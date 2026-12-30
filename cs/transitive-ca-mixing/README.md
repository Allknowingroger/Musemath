# transitive-ca-mixing — non-progress subcases (entry 471)

Own explicit definitions, explicitly non-progress; whether
transitive cellular automata are always mixing is untouched.
No general implication and no transitive-but-not-mixing
cellular automaton is proved here.

Proved: mixing implies transitivity for arbitrary sets and
for cylinders; discrete mixing is impossible on a type with
two distinct points; a cyclic successor map is transitive;
identity and constant maps are not transitive with two
distinct points; mixing is preserved under positive
iterates; the shift and complement-shift on `ℤ → Bool` are
cylinder-mixing; identity and pointwise complement are not
cylinder-transitive; a radius-1 cellular automaton commutes
with the shift and its t-th iterate at a cell depends only
on the window of radius t around that cell.

Side probes (not formalised): all 256 binary radius-1 rules
on rings of length at most 7 have no transitive example for
ring length at least 2; 2000 random radius-2 rules on each
ring of length 4, 5, 6 gave no transitive example. Cylinder
reachability on `ℤ → Bool` checked exactly for windows of
radius 1 and 2, times up to 7: shift, complement-shift and
rules 90, 150, 30 reach every pattern pair at all large
checked times; pointwise complement and rules 108, 201,
250 already fail at radius 1. No transitive-but-not-mixing
candidate found. Disclosure: a first search script printed
a wrong finite-mixing count for ring length 1; corrected —
finite mixing is impossible with at least two states.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms standard
subsets/none for printed theorems. Early runs proof-script
errors only (iterate_mul direction, ZMod NeZero instance,
abs/omega form, congr depth, id unfolding, locality final
rewrite), fixed with no statement change; those runs'
sorryAx not claimed.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/repos/title, code 11 hits
path/repo (statement/reduction/data/dossier/atlas mirrors),
no proofs/ path — non-duplicate, not crowded by exact
search. No bodies/code/diffs read. Musemath-only, nothing
upstream.
