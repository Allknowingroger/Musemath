# hypergraph-dualization — non-progress subcases (entry 473)

Own explicit definitions, explicitly non-progress; whether
minimal transversals of a hypergraph can be enumerated in
output-polynomial time is untouched. No enumeration
algorithm and no lower bound is proved here.

Proved: transversals are upward closed; the union of all
edges is a transversal when no edge is empty, and an empty
edge admits none; every transversal contains a minimal one;
minimality is characterised by private edges (each vertex
of a minimal transversal is the unique meeting point with
some edge); a minimal transversal has at most as many
vertices as the hypergraph has edges; singleton edges force
their vertex; transversals of a union are transversals of
both parts; minimal transversals form an antichain; and
every edge is a transversal of the blocker (the family of
minimal transversals), with minimal edges being minimal
transversals of the blocker.

Side probes (not formalised): exact enumeration confirms
k disjoint pairs have exactly 2^k minimal transversals,
the complete k-uniform hypergraph on n vertices has minimal
transversals exactly the (n-k+1)-sets (21, 28, 84, 120 in
the tested cases), and the Fano plane has 7 minimal
transversals of size 3. Berge's multiplication algorithm on
random 3-uniform hypergraphs (n = 14, 300 instances, 6
orderings each) had intermediate families at most about
1.96 times the final output, and at most 2.5 times on
random mixed-size instances (n = 12), so no
intermediate-blowup obstruction appeared at these sizes;
equally, no output-polynomial algorithm was found. Greedy
hitting set was within a factor 1.333 of optimum on the
random 3-uniform instances tested.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
no linter warnings in the final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twelve
printed theorems. Early runs proof-script errors only
(rewrite direction in the private-edge injection,
DecidablePred for the blocker filter, unused section
variables, deprecated push_neg), fixed with no statement
change; those runs' sorryAx not claimed.

GitHub search of all of GitHub, exact ID/title, metadata
only: 0 exact PRs/issues/title, code 16 hits path/repo
(statement/data/catalogue/dossier mirrors and unrelated
repositories), no proofs/ path — non-duplicate, not
crowded by exact search. Disclosure: the upstream
tokenised query returned 4 unrelated open review titles,
seen, no bodies read. Repository search returned 6
unrelated repositories. No bodies/code/diffs read.
Musemath-only, nothing upstream.
