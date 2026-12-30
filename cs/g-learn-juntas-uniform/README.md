# g-learn-juntas-uniform — non-progress subcases (entry 485)

Own explicit definitions, explicitly non-progress; learning Boolean
`k`-juntas from uniform random examples (optimal time / sample
complexity) is untouched. No learning algorithm, sample-complexity
bound, or lower bound is given.

`DependsOn S f` means `f` depends only on coordinates in `S`;
`IsJunta k f` means dependence on some `S` with `|S| ≤ k`. Proved:
dependence on all coordinates; monotonicity in `S`; dependence on
the empty set iff constant; constants, dictators, AND on `S`, and
parity on `S` depend only on `S`; flipping an irrelevant coordinate
does not change the value; `f` is determined by its restriction to
`S` (other coordinates set to `false`); at most `2 ^ (2 ^ |S|)`
Boolean functions depend only on a fixed `S` (injection into
restriction tables); `0`-juntas are exactly the constants.

Side probes (not formalised, juntas90_search.py): exact counts of
`k`-juntas for `n ≤ 4` (e.g. `n = 4`: 2, 10, 70, 942, 65536 for
`k = 0..4`, against the union bound `∑_{i≤k} C(n,i) 2^(2^i)`);
smallest-consistent-subset learner on random `3`-juntas (`n = 12`,
60 trials) mean test error 0.0638 at `m = 20` samples, 0 at
`m ≥ 50`; random `4`-juntas (`n = 16`, 30 trials) error 0 already
at `m = 100`; empirical influences recovered the relevant
coordinates of random `4`-juntas (`n = 20`, threshold `2^(-4)`) in
60/60 trials at `m = 200` (irrelevant coordinates have influence
exactly 0, relevant ones at least `2^(1-k)`). No improved
algorithm and no lower bound found.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs90.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all thirteen
printed theorems. Early runs proof-script errors only (beta
reduction, Function.update_of_ne name/cast, classical Fintype
instance for the subtype, restriction-table conversion, unused
variables/simp arguments), fixed with no statement change, those
runs' sorryAx not claimed; lake by elan path. No handoffs/reviews/
proof/PR bodies read or used, nothing inadvertently seen.

GitHub search of all of GitHub, exact ID/title, metadata only:
all-GitHub exact-ID 0 PRs/issues, exact-title 0, repositories 0;
code search 10 hits path/repo only (upstream statement path,
dossier/data/catalogue/atlas mirrors, no proofs/ path). Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless, nothing upstream.
