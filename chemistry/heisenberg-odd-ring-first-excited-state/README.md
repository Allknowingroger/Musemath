# heisenberg-odd-ring-first-excited-state — non-progress subcases (entry 628)

Left to Solve chemistry iteration 38 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk outage):
the first excited state of odd rings of half-integer spins.
That problem is untouched here: nothing is proved about the
first excited level of a general odd antiferromagnetic ring,
its spin, momentum, or degeneracy.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved, dealing stopped
under the two-consecutive-outage rule; no working lease,
PLAN/result notes, or release were possible. Chosen from
stored catalogue ID/title metadata, avoiding chem1–37
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: three candidates were searched first and dropped as
review-crowded on exact-ID review titles only
(`lieb-oxford-constant-equals-uniform-electron-gas`,
`march-young-kinetic-energy-upper-bound-three-dimensions`,
`mueller-functional-negative-ions`; titles only seen, nothing
read or used). For the chosen problem, upstream exact-ID
returned 0, then the all-of-GitHub exact-ID search hit a
GitHub 403 rate limit and that search scope was stopped —
no further GitHub queries this iteration. Verdict:
**crowding partly unverified** (upstream exact-ID 0;
all-of-GitHub/title/repository/code counts unverified, no
proof-on-main check by path metadata); Musemath-only
regardless. No bodies/code/diffs/handoffs read or used.

Deep search (`oddheis38_search.py`, exact diagonalisation
by `Sz` sector, `H = ∑ S_i · S_{i+1}`): odd rings
`N = 3, 5, 7, 9, 11, 13` all have ground degeneracy 4
(two `S = 1/2` doublets, `Sz = ±1/2` sectors only), ground
energies per site −0.250/−0.374/−0.408/−0.422/−0.429/−0.433.
First excited level: `N = 3` the `S = 3/2` quartet at 3/4
(gap 3/2); `N = 5` degeneracy 2 in `Sz = ±1/2` (gap
1.118034); `N = 7, 9, 11, 13` degeneracy 8 across
`Sz = ±1/2, ±3/2` (two `S = 3/2` quartets), gaps
1.048904/0.861159/0.726919/0.627709 decreasing. Finite
diagonalisation proves nothing for general odd rings.

Proved in `OddHeisSubcases.lean`: magnetisation bound;
`sz2` parity equals ring-length parity, so an odd ring has
no `Sz = 0` configuration and `|sz2| ≥ 1`; spin-flip
negation; ferromagnetic magnetisation; configuration count;
exact `Sz = ±1/2` and `Sz = ±3/2` sector dimensions for
small odd rings; particle–hole sector symmetry; bond
diagonal values and diagonal-energy bound, attained
ferromagnetically; frustration counting (even anti-aligned
count on an odd ring forces an odd, hence nonzero, aligned
count) with diagonal lower bound `(2−n)/4` above the
unattainable alternating value; exact two-spin singlet
−3/4 and triplet 1/4 eigenvalues, gap 1; triangle levels
−3/4 and 3/4, gap 3/2; `S(S+1)` values 3/4 and 15/4;
multiplet degeneracy counting (two doublets 4, two quartets
8); gap positivity and sampled gap/ground windows; scale
arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem38.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for twenty-three
printed theorems, [propext, Quot.sound] for
`aligned_at_least_one`, [propext] for
`degeneracy_counting`/`scale_window`, none for the two
sector-dimension tables. Early runs proof-script errors only
(`Int.ModEq.sum` name, sum-subtraction form, Odd witness
form, deprecated `push_neg`, unused tactic, rational-window
parentheses), fixed with no statement weakening, those runs'
sorryAx not claimed; lake by elan path from the main
snapshot.

Entry 628 QUEUED behind 627; no posting/card attempted,
nothing upstream. Next entry 629. Skip
heisenberg-odd-ring-first-excited-state as a fresh attempt
without a new first-excited-state proof or counterexample
method (e.g. a Lieb–Mattis/momentum-sector argument for odd
rings).
