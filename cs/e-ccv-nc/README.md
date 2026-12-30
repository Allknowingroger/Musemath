# e-ccv-nc — non-progress subcases (entry 472)

Own explicit definitions, explicitly non-progress; whether
comparator circuit value is in NC is untouched. No
polylog-depth evaluation algorithm and no lower bound is
proved here.

Proved: a comparator gate is the identity or a
transposition, so every comparator circuit permutes its
input values — output values are input values, constant
inputs are fixed, and the number of true wires is
preserved. Evaluation is monotone; monotone threshold maps
commute with evaluation; the 0–1 principle holds (a circuit
sorting all Boolean inputs sorts inputs from any linear
order), with the explicit 3-wire sorting network sorting
any linear order as an instance (`decide +kernel` for the
Boolean case, disclosed). Gates are idempotent and leave
their two wires ordered. An output wire after L gates
depends on at most 2L+1 input wires: agreement on the
dependency set forces agreement of the output.

Side probes (not formalised): exact BFS over wire-mask
states gives minimum sorting-network gate counts 1, 3, 5, 9
for n = 2, 3, 4, 5. Dependency width in random circuits
saturates at n within about 100 gates even for n = 32;
greedy parallel layering of random circuits needs depth
62–75 for 200 gates on 16 wires and 85–100 for 500 gates
on 32 wires, so naive layering gives no polylog-depth
evaluation. Count preservation and monotonicity held in
2000 random checks.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms standard
subsets for printed theorems. Early runs proof-script
errors only (Monotone.map_min/map_max argument form,
threshold rewrite direction, decide simplification,
Sorted decidability unfolding, deprecated push_neg),
fixed with no statement change; those runs' sorryAx not
claimed.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/repos/title, code 9 hits
path/repo (data/catalogue/dossier/atlas mirrors), no
proofs/ path — non-duplicate, not crowded by exact
search. No bodies/code/diffs read. Musemath-only, nothing
upstream.
