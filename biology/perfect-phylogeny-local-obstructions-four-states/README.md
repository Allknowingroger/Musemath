# Perfect phylogeny local obstructions, 4 states — certified [5, 5], non-progress

Explicit minimally incompatible set of **5 four-state characters**
on 5 taxa (rows = taxa, columns = characters):

```
1 1 2 2 2
2 1 1 3 3
3 2 1 1 4
4 3 3 1 1
1 4 4 4 1
```

**Incompatibility.** The state-1 class of character *i* is
A₀={0,4}, A₁={0,1}, A₂={1,2}, A₃={2,3}, A₄={3,4} (taxon indices):
consecutive classes (cyclically) meet in one taxon, non-consecutive
classes are disjoint. So the Aᵢ form an induced 5-cycle in the
partition-intersection graph. In a perfect phylogeny each Aᵢ would
induce a connected subtree, and subtree intersection graphs of a
tree are chordal (Buneman/Steel chordal characterization, as cited
in the brief); an induced C₅ is not chordal, so the five characters
are incompatible. `run.py` verifies the intersection pattern exactly.

**Minimality.** For each character omitted, `run.py` embeds an
explicit perfect phylogeny for the remaining four characters (tree
nodes labelled by state vectors, every taxon a node) and verifies
exactly that it is a tree and every state class induces a connected
subtree. Compatibility is hereditary, so every proper subset is
compatible.

**Claim.** Interval [5, 5] = the size k of this minimally
incompatible set, i.e. k = 5 is attained and f(4) ≥ 5 if f(4)
exists. This equals the brief's known lower bound
(⌊4/2⌋⌈4/2⌉+1 = 5, current best k = 5) and is **explicitly
non-progress**: progress needs a minimally incompatible set with
k ≥ 6. A bounded search for k = 6 (random matrices, exhaustive
merge variants of the C₆ analogue of this construction, random
completions on 7–12 taxa) found none; heuristic only, nothing
claimed from it.

Duplicate-disclosed: 10 open PRs on this problem may already
certify k = 5 or stronger. Handoff/review bodies were not read or
used; no upstream code was read or copied; no Builds-on.
