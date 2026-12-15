# Independent exact re-check of a 6-neuron CTLN counterexample — interval [5, 6]

**Disclosure first: this is not progress.** Open pull requests on this
problem (e.g. #5, #9, #54, #63, #121, #123, #257, #266, #393, #621 in
lefttosolve-bio/left-to-solve-biology, as listed by the desk on
2026-12-15) already certify the sharper interval [6, 6] and
standard-parameter (epsilon, delta) = (1/4, 1/2) examples. This
contribution only re-verifies, independently and exactly, that a
6-neuron counterexample exists, giving the weaker interval [5, 6]. It
was prepared duplicate-disclosed and should not be merged ahead of, or
instead of, the existing [6, 6] work.

## What run.py computes

The graph on 6 vertices is given by row masks `[52, 21, 57, 7, 45, 18]`
(bit `j` of row `i` is set iff there is an edge `j -> i`); it was found
by the author's own simulated-annealing search at small epsilon on the
line delta = 29 epsilon/25 (the parameter line of Geneson,
arXiv:2607.21396; no graph or code was copied from any pull request).
Parameters: epsilon = 1/100, delta = 29/2500, theta = 1.

Everything is exact rational arithmetic (`fractions.Fraction`); there
are no floats and no error bounds to estimate. The program checks:

1. Legality: delta > 0 and 0 < epsilon < delta/(1+delta).
2. The fixed point solving `(I - W) x = 1` (exact Gaussian elimination,
   with an exact residual check) has all coordinates > 0, so the
   support is all six vertices and there are no off-support
   inequalities to check.
3. Stability: the characteristic polynomial of `-I + W` is formed by
   the Faddeev-LeVerrier recursion over the rationals, and all six
   Routh-Hurwitz determinants are strictly positive, so every
   eigenvalue of `-I + W` has negative real part.
4. The graph has 19 of the 30 possible directed edges, so the full
   support is not a clique, hence not a target-free clique.

That certifies a counterexample with 6 neurons: the minimal number of
neurons is at most 6.

## The lower bound 5

This is **not** computed here. It is the known theorem stated in the
problem brief (supports of size at most 4 are always target-free
cliques; see the brief's references, in particular Geneson,
arXiv:2607.21396, and Curto-Morrison's survey). Combining that cited
lower bound with the computed upper bound gives the claimed interval
[5, 6]. The harder direction — excluding n = 5, which would give
[6, 6] — is exactly what the existing open pull requests already do,
and this program does not attempt it. A bounded heuristic search for a
standard-parameter counterexample at n = 7..14 also found none in this
iteration; that negative search result is not a proof and is not
claimed.

## Error analysis

None is needed beyond exactness: every quantity is a rational number
computed by exact operations, every inequality checked is strict, and
the printed interval endpoints are the exact integers 5 and 6. The
only non-computational input is the cited size-at-most-4 theorem for
the lower endpoint, flagged above so a reader does not mistake [5, 6]
for a self-contained exclusion of smaller supports.
