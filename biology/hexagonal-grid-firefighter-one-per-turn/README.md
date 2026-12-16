# Hexagonal-grid firefighter: no boundary-protection containment within 8 turns

Certified interval **[8, 8]**, explicitly **non-progress** and
**restricted**. The problem asks whether the hexagonal (honeycomb)
grid is 1-containable: infection starts at one vertex, each turn one
uninfected vertex is protected, then infection spreads to every
unprotected neighbour of an infected vertex. This is open
(conjectured not containable; brief records surviving rate at least
2/3, and containment with one extra vaccination on a single turn).
Nothing here decides it.

## What [8, 8] means

8 is the number of initial turns within which containment is ruled
out **for strategies that protect a boundary vertex every turn**
(boundary = unburnt, unprotected, adjacent to burnt). Strategies
that protect non-boundary vertices are **not** ruled out by this
computation, and no claim is made about them. The brief's partial
progress (a Lean proof of non-containment within T turns for all
strategies, or beating the 2/3 surviving rate) is not achieved;
this is a finite exhaustive check of a restricted strategy class,
labelled as such.

## Method (run.py, exact integer arithmetic only)

- Honeycomb graph on vertices `(i, j, s)`, `s ∈ {0,1}`, with
  `(i,j,0)` adjacent to `(i,j,1), (i-1,j,1), (i,j-1,1)` and
  `(i,j,1)` adjacent to `(i,j,0), (i+1,j,0), (i,j+1,0)`. run.py
  asserts 3-regularity and bipartiteness on the interior of the
  finite window (vertices within distance 12 of the origin; all
  states reached lie within distance 8, asserted).
- Breadth-first enumeration of all boundary-protection strategies to
  depth 7. States `(burnt, protected, boundary)` are bitmasks,
  canonicalised under the 6 automorphisms fixing the origin
  (explicit coordinate formulas in run.py; adjacency preservation
  asserted), candidate protections deduplicated under each state's
  stabiliser. Canonical state counts by depth:
  1, 1, 2, 11, 84, 849, 11314, 192925.
- Minimum boundary size by depth: 3, 4, 5, 6, 7, 8, 9, **10** at
  depth 7. Containment within 8 turns would require boundary ≤ 1 at
  the start of some turn ≤ 8; instead every boundary-protection
  strategy still has ≥ 10 boundary vertices at the start of turn 8.
- Cross-check: a no-symmetry exact BFS to depth 5 (counts
  1, 3, 12, 66, 504, 5094) gives the same minimum boundary at every
  depth ≤ 5, validating the canonicalisation where they overlap.

## Disclosure

Checker note: this is a Lean-contract problem, so the biology
evidence format check rejects an `evidence/...` contribution
(it expects a Statements/ or proofs/ Lean file); that rejection is
recorded in checker-output-27.txt. The biology run checker
(`tools/biology_run.sh`, unshare sandbox) does re-run run.py and
certifies the interval [8, 8] inside the claim by exact rational
comparison, exit 0. No Lean statement or proof is claimed.

Duplicate-disclosed: 4 open PRs (#35, #81, #249, #346) on this
problem may already certify this or stronger (including possibly
all-strategy non-containment for larger T). Handoff/review bodies
were not read or used; no upstream code was read or copied; no
Builds-on. Route: desk `next` re-dealt only skip-list problems
across 8 bounded attempts; this problem was leased by explicit id
after a 12-problem crowding scout (least crowded, 4 open PRs).
