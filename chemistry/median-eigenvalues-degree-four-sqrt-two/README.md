# median-eigenvalues-degree-four-sqrt-two — non-progress subcases (entry 639)

Left to Solve chemistry iteration 49 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): with at most four
neighbours per atom, is √2 the true limit of the frontier
levels, with one exception? This is a File entry whose checker
is not ready, so it cannot be settled on the desk; a verified
Lean subcase is not a settlement, and "proof accepted ·
statement being verified" elsewhere is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-48 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 1 result, 0 exact; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5
hits, path/repo only, none with the exact ID in
path/repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. No bodies,
code, diffs, or handoffs were read or used, no rate limit hit.

Deep search (`median49_search.py`, `median49b_search.py`):
upper median means eigenvalue index `(n-1)/2` in descending
order in this shadow. Torus grids, circulants, K4,4 and Q4
all had upper median at most 0.618034; random four-regular
graphs (about 60 trials each, n=12..100) had maximum upper
median falling from 0.599583 at n=12 to 0.124632 at n=100.
Exhaustive max-degree-four graphs for n=3,4,5,6 gave best
upper medians 0, 1, 0.618034, 1 (a first exhaustive run
including n=8 was too large, was killed, and was bounded to
n≤6; a first random-subgraph run also errored on a missing
regular graph and its completed part is reported as above).
Disjoint copies of K5, the octahedral graph and the diamond
had upper medians -1, 0, 0. Edge-swap local search on
four-regular graphs reached 1.0 at n=16, 0.838661 at n=24,
0.700992 at n=32, 0.592228 at n=48; annealing general
max-degree-four graphs at n=9,11,13,15,21 reached at most
1.0. Nothing approached √2 ≈ 1.414214 in these shadows, and
no sharpness example, exception, or impossibility proof was
found; the exact posed median/frontier definition was not
extracted, so these numbers are shadow evidence only.

Proved Lean subcases, explicitly non-progress
(`MedianEigenvalueSubcases.lean`): √2 bounds; eigenvalues
above/below the median index compared with the upper median;
count shadow (median above `t` forces the whole top block
above `t`); moment bound
`((n-1)/2 + 1) * median^2 ≤ ∑ lam^2` for a nonnegative
median, and with the adjacency shadows `∑ lam^2 = 2m`,
`m ≤ 2n` the degree-four bound `≤ 4n` (only giving
`median^2 ≤ 8` at scale, far weaker than √2, recorded
plainly); bipartite symmetry forcing even upper median
nonnegative and odd median zero; interlacing, shift and
scale shadows; trace-zero/nonnegative median zero; explicit
matching/K5/octahedral spectrum medians 1, -1, 0; search
and scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem49.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-two
printed theorems and `[propext, Quot.sound]` for two; lake
by elan path from the main snapshot. Early runs had
proof-script errors only (sqrt-bound rewrite direction,
constant-sum rewrite form, bipartite m=0 simp recursion,
unused-variable warning), fixed with no statement
weakening; those runs' sorryAx is not claimed.

Entry 639 QUEUED behind 638, no posting/card attempted;
nothing upstream. Next entry 640.
Skip `median-eigenvalues-degree-four-sqrt-two` as a fresh
attempt without the exact posed statement or a new
median-bound/sharpness method.
