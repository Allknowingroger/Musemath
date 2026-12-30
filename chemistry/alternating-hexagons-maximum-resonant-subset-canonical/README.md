# alternating-hexagons-maximum-resonant-subset-canonical — non-progress subcases (entry 643)

Left to Solve chemistry iteration 53 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): do the most sextets drawn
inside one maximal set of alternating rings always fix the
remaining double bonds? The posed notions of alternating ring,
maximal set, sextet and canonical remainder are unpinned here.
This is a File entry whose checker is not ready, so it cannot
be settled on the desk; a verified Lean subcase is not a
settlement, and "proof accepted · statement being verified"
elsewhere is not settled chemistry.

Scouting: desk batches a and b each returned two
`steps_paused` errors, dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent.
Chosen from stored catalogue ID/title metadata, avoiding
chem1-52 done/dropped problems. No working lease,
PLAN/result notes, or release were possible. Disclosure: a
catalogue `known` field seen in an earlier iteration
contains an explicit degree-4 formula for a sibling entry;
it was not used or copied, and `known` fields were not
printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 2 returned, 0 exact; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5
hits, path/repo only, none with the exact ID in
path/repository, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. No bodies,
code, diffs, or handoffs were read or used, no rate limit
hit.

Deep search (`althex53_search.py`, `althex53b_search.py`,
`althex53c_search.py`, `althex53d_search.py`): fixed
polyhexes, Kekulé perfect matchings, alternating hexagons
(three alternating matching edges), pairwise vertex-disjoint
sextet sets. With holes allowed, the naive per-matching
reading fails at `h = 6`: the ring of six cells around a
missing cell (`n = 24`, 20 Kekulé matchings) has a matching
with no alternating hexagon, so the maximum disjoint set is
empty and the remainder is not unique; 1 such shape at
`h = 6`, 7 at `h = 7`. Hole-free, the per-matching reading
still fails at coronene (`h = 7`, `n = 24`): a matching
whose maximum disjoint alternating set has size `1` and
whose remainder has at least two perfect matchings (1 bad
shape at `h = 7`, none at `h ≤ 6`). The global
Clar-maximum reading (maximum over all matchings) behaved
better: every hole-free shape with `h ≤ 8` enumerated had a
unique remainder matching for every maximum sextet set
(Clar distributions at `h = 6, 7, 8`:
3/102/336/42, 3/186/1068/748/9, 3/405/2703/4788/711 over
483, 2014, 8610 shapes with a Kekulé matching; 99 hole
shapes skipped at `h = 8`). Which reading is posed is not
extracted; no general proof and no hole-free global-Clar
counterexample found.

Proved Lean subcases, explicitly non-progress
(`AlternatingHexagonSubcases.lean`): alternating-pattern
basics (adjacent edges differ, opposite edges agree, exactly
three double bonds, two distinct patterns, flip swaps them);
disjoint-sextet counting (`6k` vertices covered, `k ≤ n/6`,
remainder even, remainder bond count); Clar bound
`3k ≤ 2h + 1` from the vertex shadow `n ≤ 4h + 2`, and every
ring a disjoint sextet forces `h ≤ 1`; maximum cannot-add
and maximal-versus-maximum logic; Clar monotonicity under
enlarging the ring set; canonical-remainder uniqueness logic
both ways; alternating-cycle flip counts; enumerated search
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem53.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms subsets of
`[propext, Classical.choice, Quot.sound]` for all
twenty-four printed theorems (five with none); lake by elan
path from the main snapshot. Early runs proof-script errors
only (beta-reduction/`Bool.not` form in the flip proof),
fixed with no statement weakening, those runs' sorryAx not
claimed.

Entry 643 QUEUED behind 642, no posting/card attempted;
nothing upstream. Next entry 644.
Skip `alternating-hexagons-maximum-resonant-subset-canonical`
as a fresh attempt without the exact posed definitions or a
new canonical-remainder proof/counterexample method.
