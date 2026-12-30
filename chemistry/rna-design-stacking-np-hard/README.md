# rna-design-stacking-np-hard — non-progress subcases (entry 622)

Left to Solve chemistry iteration 32 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
is designing an RNA sequence for a given fold NP-hard in the
stacking model? No exact statement was extracted (desk outage,
below); that question is untouched here — no NP-hardness
proof, polynomial algorithm, or reduction for RNA design in
any stacking model is proved or refuted.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem32.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--31 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only,
for the chosen problem: upstream exact-ID 0, all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 11
hits, path/repo only, exact-ID paths being the upstream
statement path, no `proofs/` path. Verdict: **non-duplicate,
not crowded by exact search, no proof on main by path
metadata**; Musemath-only regardless. Dropped crowded
candidate searched first, metadata only:
`fewest-protons-nonconvex-electron-energies` (variant proof
and reduction paths on upstream main by path metadata). No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`rna32_search.py`, own simplified stacking
shadow: pair scores GC/CG -3, AU/UA -2, GU/UG -1, stacking
bonus -1 per adjacent nested pair, minimum hairpin loop 3):
exact enumeration at n=8 (16 structures, all 65536 sequences)
found every structure designable as a unique MFE structure,
41946 sequences with unique MFE; exact at n=10 (65
structures, all 1048576 sequences) again every structure
designable, 665819 unique-MFE sequences. Local-search design
at n=14 succeeded (target unique MFE) for 57/60 random
targets with at least four pairs; at n=20 (106633 structures)
for 26/40 targets with at least six pairs, median final gap
-1. No hardness evidence either way: small cases are fully
designable in this shadow and heuristic design usually
succeeds, which says nothing about worst-case complexity.

Proved in `RnaDesignSubcases.lean`: Watson--Crick complement
involution with no fixed base; ordered pair counts 4 (WC)
and 6 (with wobble); sequence count `4^n` and pairing-function
count `n^n` search-space bounds; stacking-energy bounds
`[-3m, 0]`, adding a stack never raises energy, additivity
over splits, reversal invariance; compatible-sequence count
bound `6^k * 4^(n-2k) <= 4^n`; certificate pair-check bound
(NP-membership shadow); DP state/transition arithmetic for a
helix; threshold monotonicity; integer MFE gap at least one;
unique-MFE shadow; Catalan-style recurrence bound `4^n`;
complement preserves compatibility; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem32.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` or subsets
`[propext, Quot.sound]` / `[propext]` for twenty-one printed
theorems. Early runs proof-script errors only (decidable
instance for `comp_ne_self`, multiplication-order form,
unknown `Fin.sum_univ_rev` name, squared-equation
simplification), fixed with no statement weakening, those
runs' sorryAx not claimed; lake by elan path from the main
snapshot.

Entry 622 QUEUED behind 621; no posting/card attempted,
nothing upstream. Next entry 623. Skip
rna-design-stacking-np-hard as a fresh attempt without a new
hardness-reduction or polynomial-algorithm method.
