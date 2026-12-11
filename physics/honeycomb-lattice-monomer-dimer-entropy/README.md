# honeycomb-lattice-monomer-dimer-entropy: certified enclosure

Problem: https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy

Claim: `0.564 <= h_hc <= 0.601`, where `h_hc = lim ln M(m,n)/(mn)`
and `M(m,n)` counts matchings of the brick-wall honeycomb graph
`H(m,n)` of the statement (empty matching included).

Scope, stated plainly: this is a rigorous enclosure proved by an
explicit strip computation, but it is **not progress** against the
best proved bounds in the brief
(`0.58170036482 <= h_hc <= 0.58170036794`, Abert–Csikvari–Hubai).
It satisfies the exact contract (rational endpoints, proved finite
computation) and nothing more is claimed.

## Strip transfer matrix

Fix strip height `m = 12`. Process `H(12, n)` column by column.
A mask in `{0,1}^12` records which vertices of the current column
are already occupied by a horizontal dimer from the previous
column. Given the mask, a matching of the column (monomers,
horizontal dimers to the next column, and vertical dimers where
the brick wall has them: between rows `i, i+1` in column `j` iff
`i + j` is even) produces the next mask. `run.py` enumerates these
transitions; as a graph check it reproduces the statement's values
`M(1,2) = 2`, `M(2,3) = 18`, `M(2,5) = 148`, `M(4,4) = 2679`.

Let `A` be the two-column transfer matrix (columns of both
parities composed), a nonnegative `4096 x 4096` integer matrix.
Every entry of `A` is at least 1: from any mask one column can
reach mask `0` (all remaining vertices monomers), and from mask
`0` one column can reach any mask (horizontal dimers exactly on
its support). So `A` is positive, Perron–Frobenius applies, and
with `rho` its spectral radius,

    M(12, 2t) = e_0^T A^t e_0,   (1/(2t)) ln M(12, 2t) -> (1/2) ln rho.

`run.py` embeds a positive integer vector `v` (a rounded Perron
vector) and verifies in exact integer arithmetic that

    916836 v <= A v <= 916873 v   componentwise,

so by Collatz–Wielandt `916836 <= rho <= 916873`.

## Lower bound: tiling with separator rows

Tile a large box by horizontal blocks of height 13: a strip
`H(12, n)` plus one separator row. Restrict to matchings with no
vertical dimer between a strip and a separator row or between
blocks. Such a matching is independently a matching of each strip
and a matching of each separator row (a path on `n` vertices,
`Fib(n+2)` matchings, growth rate the golden ratio `phi`). Hence,
per site,

    h_hc >= [ (1/2) ln rho + ln phi ] / 13
         >= [ (1/2) ln 916836 + ln phi ] / 13
         = 0.56504259... > 0.564,

the last step checked in interval arithmetic.

## Upper bound: partition into strips

Partition a large box into horizontal strips of height 12. A
matching is determined by (a) its vertical dimers crossing strip
boundaries — at most `ceil(n/2)` available edges per boundary
(the brick wall has vertical edges in alternate columns), so at
most `2^(n/2 + O(1))` choices per boundary — and (b) its
restriction to each strip, which is a matching of `H(12, n)` with
some vertices deleted, hence injects into the `M(12, n)` matchings
of the strip (deleting vertices cannot create matchings). With at
most `(height)/12 + O(1)` strips and boundaries, per site,

    h_hc <= [ (1/2) ln rho + (1/2) ln 2 ] / 12
         <= [ (1/2) ln 916873 + (1/2) ln 2 ] / 12
         = 0.60091130... < 0.601,

checked in interval arithmetic. (Partial strips at the boundary
of a finite box contribute `o(1)` per site.)

## What run.py checks

Exact integer arithmetic: the four matching counts above, and the
componentwise Collatz–Wielandt inequalities for the embedded
vector. Interval arithmetic (`mpmath.iv`, 30 digits) only for the
two logarithm evaluations. Runtime about a second. It prints
`{"interval": ["0.564", "0.601"]}`.

Disclosure: prepared from the local brief; competing open PRs /
crowding are unverified (no GitHub search was made for this
iteration). No upstream proof, PR or reduction body was read or
copied; the argument is the standard strip transfer-matrix bound
with elementary tiling/partition estimates.
