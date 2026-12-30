# hexagonal-and-cubic-ice-same-residual-entropy — non-progress subcases (entry 605)

Left to Solve chemistry iteration 15. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
hexagonal and cubic ice have exactly the same residual entropy;
catalogue metadata: S_h >= S_c is proved, both at least log(3/2),
numerically exp(S_h) = 1.5074674(38) and exp(S_c) = 1.5074660(36)),
which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--14 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 exact (2 non-matching counted only),
all-of-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 14 hits, path/repo only, exact-ID paths being the upstream
statement path and a dossier mirror, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on main
by path metadata; Musemath-only regardless. No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`ice15_search.py`, exact backtracking enumeration of
ice-rule orientations — indegree = outdegree = 2 at every vertex —
on finite 4-regular graph shadows, not the ice lattices): K5 has
24 configurations; circulants C_n(1,2) for n = 7..16 have
60, 96, 154, 248, 400, 646, 1044, 1688, 2730, 4416 (per-vertex
factor falling 1.795 to 1.690); C_n(1,3) and random 4-regular
graphs similar, all above Pauling's 3/2, as expected for small
loopy shadows. No equality proof or counterexample found.

Proved in `IceEntropySubcases.lean`: local choices C(4,2) = 6 and
fraction 6/16 = 3/8; Pauling estimate 2^(2N) (3/8)^N = (3/2)^N,
its log and entropy per oxygen log(3/2); entropy monotonicity,
congruence, difference as log ratio, additivity over products,
power scaling, nonnegativity and upper bound log M; local ice-rule
equivalences and even defect; handshake bond count 2N; total
orientations 4^N; gap nonnegativity and equality iff gap zero;
catalogue numeric window (both exp values above 3/2, differing by
1.4e-6); exp(entropy)^N = W; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem15.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-one printed
theorems, `[propext, Quot.sound]` for two, none for
`local_choices`. Early runs proof-script errors only (norm_num on
Nat.choose and on trailing-zero decimals, replaced by decide and
exact fractions; log_rpow argument form), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.
Entry 605 QUEUED behind 604, no posting/card attempted; nothing
upstream. Next entry 606.
