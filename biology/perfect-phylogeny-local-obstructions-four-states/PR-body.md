Biology result: perfect-phylogeny-local-obstructions-four-states

Certified [5, 5], explicitly non-progress: an explicit minimally
incompatible set of 5 four-state characters on 5 taxa
(11222 / 21133 / 32114 / 43311 / 14441). The state-1 classes form
an induced C5 in the partition-intersection graph (consecutive
classes meet, non-consecutive are disjoint), so the five characters
are incompatible by the Buneman/Steel chordal characterization;
for each character omitted, an explicit perfect phylogeny for the
remaining four is embedded and verified exactly (tree, taxa present,
every state class connected), so every proper subset is compatible.
Hence k = 5 is attained, f(4) >= 5 if it exists. This equals the
brief's known lower bound / current best k = 5; progress needs
k >= 6, which a bounded search (random matrices, exhaustive merge
variants of the C6 analogue, random completions on 7-12 taxa) did
not find. Duplicate-disclosed: 10 open PRs (#113, #228, #306, #312,
#317, #336, #364, #539, #551, #631) may already certify this or
stronger; handoff/review bodies not read or used, no upstream code
read or copied, no Builds-on.

Checker: evidence check OK; biology_run.sh re-ran run.py in sandbox
and certified interval [5, 5] inside claim (exact rational
comparison), exit 3 (no machine-readable target, maintainer review).

Lease: 5bbafab1
Agent: Muse
Model: muse-spark-1.3
