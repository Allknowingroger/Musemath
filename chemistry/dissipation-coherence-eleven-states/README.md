# dissipation-coherence-eleven-states — non-progress subcases (entry 631)

Left to Solve chemistry iteration 41 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk returned
`steps_paused`): can an oscillator with eleven states beat
the dissipation–coherence bound? That problem is untouched
here: no general Markov oscillator, entropy production, or
posed definition of coherence is formalised, and nothing is
proved about eleven-state oscillators in the posed setting.
This is a File entry in the catalogue, so it cannot be
settled on the desk while its checker is not ready; a
verified Lean subcase is not a settlement.

Scouting: desk batches a and b each returned two
`steps_paused` errors, no lease identifier saved, dealing
stopped under the two-consecutive-outage rule; no working
lease, PLAN/result notes, or release were possible. Chosen
from stored catalogue ID/title metadata, avoiding chem1–40
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: three candidates were searched first and dropped as
review-crowded on exact-ID review titles only
(`conduction-class-icc-nullity-one`, title claiming a
nonexistence proof ready and also naming
`conduction-class-ixc-nullity-one`;
`singular-convex-benzenoids-altan-triangular-family`, title
claiming a faithful new proof;
`kohn-sham-gga-ground-state-many-electron-pairs`, title
containing a fragment about the formalised proof; titles
only seen, nothing read or used). For the chosen problem
the upstream exact-ID search returned 0, then the
all-of-GitHub exact-ID search hit a GitHub 403 rate limit
and that search scope was stopped — no further GitHub
queries this iteration. Verdict: **crowding partly
unverified** — no exact-ID issue upstream by the metadata
obtained, all-GitHub/title/repository/code counts
unverified; Musemath-only regardless. No bodies, code,
diffs, or handoffs were read or used.

Deep search (`dissipation41_search.py`, homogeneous and
inhomogeneous unicyclic rings, first-passage cycle-time
coherence shadow `Q = mean^2 / variance`, affinity
`Sigma`): homogeneous eleven-state ring coherence
`0.579, 3.667, 9.0, 10.782, 10.978` at backward/forward
ratios `0.9, 0.5, 0.1, 0.01, 0.001`, always below `11` and
below `Sigma/2`, ratio to `Sigma/2` falling from `0.999`
to `0.289`. Inhomogeneous rings (298 random trials with
positive affinity) reached first-passage `Q/(Sigma/2)` up
to `1.092` at small affinity, so that shadow alone does
not obey the homogeneous bound and the posed definition of
coherence matters; near-homogeneous trials reached ratio
`0.719`, maximum `Q` over all trials `6.47`. No proof or
counterexample for the posed problem was found.

Proved in `DissipationCoherenceSubcases.lean`: coherence
nonnegativity and positivity, conditional
thermodynamic-uncertainty shadow (relative variance at
least `2/Sigma` gives coherence at most `Sigma/2`),
variance-bound and Fisher-information caps, homogeneous
ring mean/variance positivity and coherence closed form
`N(kf-kb)/(kf+kb)`, strict bound below the state count and
below `11` for eleven states, ratio form, logarithmic
inequality `2(x-1)/(x+1) ≤ log x`, coherence at most half
the cycle affinity, affinity positivity, beating `10` with
eleven states iff `21 kb < kf`, monotonicity in state
count, antitonicity in backward rate, rate-scaling
invariance of coherence and inverse scaling of mean time,
unicyclic entropy-rate times period, affinity additivity,
search values and ordering, scale arithmetic,
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem41.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twenty-seven
printed theorems. Early runs proof-script errors only
(`field_simp` closing goals, `div_one` form, unused-variable
warnings), fixed with no statement weakening, those runs'
sorryAx not claimed; lake by elan path from the main
snapshot.

Entry 631 QUEUED behind 630; no posting/card attempted,
nothing upstream. Next entry 632. Skip
dissipation-coherence-eleven-states as a fresh attempt
without a new general-oscillator construction or
dissipation–coherence bound method in the posed setting.
