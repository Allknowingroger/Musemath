# Bd reducers of fixation: exhaustive certificate for N <= 8

Certified interval **[8, 8]**, explicitly **non-progress**: partial
progress for this problem is counted only from N0 >= 10, and the
brief already reports a curator float scan over all connected graphs
on 3 to 7 vertices. [8, 8] is the exhaustive bound attained here,
not a value of the largest such N0, and existence of a Bd reducer
(weighted, or on N >= 9 vertices) remains open.

## Result

No connected unweighted graph on N <= 8 vertices is a Bd reducer of
fixation. `run.py` verifies this exactly (stdlib only, no floating
point):

- For N = 3..8 it embeds adjacency bitmasks for
  2, 6, 21, 112, 853, 11117 graphs respectively (12111 total),
  packed as little-endian uint32, base85-encoded. It checks the
  counts against the known numbers of connected unlabelled graphs
  (OEIS A001349), distinctness, nonincreasing degree sequences,
  connectedness, and that each mask is maximal among its relabelings
  with nonincreasing degree sequence. Isomorphic graphs share that
  maximum, so the masks are pairwise non-isomorphic and, with the
  cited count, exhaust all connected unweighted graphs on N
  vertices. (N = 1, 2 are regular, covered below.)
- Regular graphs satisfy Phi_G = Phi_0 exactly: the mutant-set
  chain depends only on |S|, since total add and remove rates out
  of S are both (1/d) times the number of cut edges, up to the
  fitness factors r and 1. So they are not reducers.
- Every non-regular graph in the list has exact rational derivative
  Phi_G'(1) != Phi_0'(1) = (N-1)/(2N), computed via the
  weak-selection formula

      Phi_G'(1) = 2/(N^2 Z) * sum_{edges (i,j)} tau_ij/(d_i d_j),

  where d_i are degrees, Z = sum_i 1/d_i, and tau_ij is the expected
  coalescence time of ancestral lineages started at i, j (lineage at
  x jumps to a neighbour z with probability 1/(N d_z) per step).
  Derivation: perturbing mutant-set absorption probabilities at
  r = 1 gives occupation sums of C(S)/(N Z),
  C(S) = sum_{cut edges} 1/(d_i d_j); voter-model duality turns the
  occupation sum into the pair-coalescence expression. The tau
  linear system over unordered pairs is solved exactly by
  fraction-free (Bareiss) integer elimination with rational
  back-substitution.
- A reducer needs Phi_G(r) < Phi_0(r) on both sides of r = 1 with
  Phi_G(1) = Phi_0(1) = 1/N, forcing equal derivatives. Unequal
  derivatives therefore certify non-reducer (Phi_G >= Phi_0 on one
  side of 1), which is the brief's witness condition in derivative
  form.

## Error analysis

There is no numerical error: graph enumeration is verified against
the cited counts plus canonical-form checks, and every derivative
is an exact rational compared exactly with (N-1)/(2N). The only
external inputs are the A001349 counts and the derivative formula
derived above (also stated in the `run.py` docstring). Runtime is a
few minutes, dominated by the 11117 graphs on 8 vertices.

## Disclosure

Duplicate-disclosed: 10 open PRs (#17, #164, #188, #224, #284,
#288, #315, #359, #363, #536) may already certify this or stronger.
Handoff/review bodies were not read or used; no upstream code was
read or copied; no Builds-on. The graph representatives were
generated independently (degree-sorted enumeration with canonical
filter) and are verified inside `run.py` rather than trusted.
