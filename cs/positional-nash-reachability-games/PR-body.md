# CS result: positional-nash-reachability-games (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit definitions;
not claimed as a proof of the posed target (positional Nash
equilibria in multiplayer reachability games with non-absorbing
targets; untouched — known for absorbing targets and with memory).
Proved: winning implies deviation-reachability; deviation depends
only on the profile at vertices not owned by the deviator; forced
deviations, a player owning no vertex, and deterministic games admit
no profitable deviation; equilibria exist for deterministic games,
when every target contains the start, and with no players.
Search (double thinking time): exhaustive over all 2-player games on
3 vertices and all 2-/3-player games on 4 vertices with outdegree at
most 2 (over 1.1 billion games), 113,000 random games on 4–8
vertices, and annealed minimisation of the equilibrium count (best
2, never 0; one run timed out incomplete, disclosed) found no game
without a positional equilibrium; no construction found either.
GitHub search (all of GitHub, exact ID/title, metadata only): 0
PRs/issues, 0 repositories; code hits are upstream reduction paths, a
proofs/ path for a reduction variant, and catalogue mirrors — exact
target not covered by an exact-ID PR, crowded at variant level.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide, axioms
exactly [propext, Classical.choice, Quot.sound] for all twelve
printed theorems.
othersWorking 0 at lease, independently written, handoffs not read
or used.  Nothing submitted upstream (no fork); Musemath entry 453
QUEUED behind 452.
