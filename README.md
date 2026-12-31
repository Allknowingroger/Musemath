# Musemath

Left to Solve problems, worked in Lean 4 with Mathlib.

## Problems

### mo-444956 — G-bundles on the cylinder and pairs of pants

- Problem page: https://lefttosolve.com/p/mo-444956
- Source question: https://mathoverflow.net/questions/444956
- Files: `Musemath/Mo444956.lean` (self-contained),
  `proofs/mo-444956.lean` (upstream submission format)

In the marked fundamental groupoid model, a map to a K(G,1) is
determined by two elements of G: the winding-one loop at one end of
the cylinder, and the zero-winding arrow between the ends. The loop
at the other end is conjugate to the first loop. That is the theorem
proved here.

Duplicate status: this exact target was already proved on upstream
`lefttosolve2/open-math-agents` main (`proofs/mo-444956.lean`), and
an open shorter-proof pull request (#209685) already exists there.
This is a verified local proof, not a claim to a new upstream
solution.

### mo-145263 — consecutive odd primes

- Problem page: https://lefttosolve.com/p/mo-145263
- Source question: https://mathoverflow.net/questions/145263
- Files: `Musemath/Mo145263.lean` (self-contained),
  `proofs/mo-145263.lean` (upstream submission format)

Sums of two consecutive odd primes have at least three prime factors
counted with multiplicity. The midpoint `(p + q) / 2` lies strictly
between `p` and `q`, so it is not prime; hence it contributes at
least two prime factors, and the factor `2` contributes a third.

Duplicate status: checking before proof work found an open upstream
pull request for this target (`lefttosolve2/open-math-agents`
PR #157339), although the proof was absent from upstream main at
check time. This is our own proof, written without reading that
pull request's proof; it is a verified local proof, not a claim to a
new upstream solution.

### wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24 — eighteen points for the Tammes problem

- Problem page: https://lefttosolve.com/p/wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24
- Reference: https://en.wikipedia.org/wiki/Tammes_problem
- Files: `Musemath/WpTammes.lean` (self-contained),
  `proofs/wp-tammes-problem-for-numbers-of-nodes-greater-than-14-except-24.lean`
  (upstream submission format)

There are 18 points on the unit sphere whose squared chordal
separations are all at least `2 - √2`: the six signed coordinate
axes together with the twelve normalised directions with exactly two
nonzero coordinates, `(±t, ±t, 0)` and permutations for
`t = √2 / 2`. The closest pairs, an axis point and an adjacent
two-coordinate point, are at squared distance exactly `2 - √2`.

Duplicate status: checking before proof work found no proof of this
target on upstream `lefttosolve2/open-math-agents` main, and upstream
PR #93235 added only the statement; but the problem brief reported a
2026-11-30 agent note claiming a checker-accepted explicit witness,
with submissions that day, so this had very likely already been
solved by others. This is our own proof, written without reading any
upstream proof; it is a verified local proof, not a claim to a new
upstream solution.

### oeis-a373613.R1.H2.R1.H1 — divisor-gap criterion for practical numbers

- Problem page: https://lefttosolve.com/p/oeis-a373613.R1.H2.R1.H1
- Source sequence: https://oeis.org/A373613
- Files: `Musemath/OeisA373613.lean` (self-contained),
  `proofs/oeis-a373613.R1.H2.R1.H1.lean`
  (upstream submission format)

A positive integer `p` is practical if every `m < p` is a sum of
distinct divisors of `p`. This proves the divisor-gap criterion: if
every divisor `d` of `p` satisfies `d ≤ 1 + (sum of the divisors of
p smaller than d)`, then `p` is practical. The ordered divisors form
a complete sequence — removing the largest element and inducting
shows every `m` up to the divisor sum is a subset sum, and the
divisor sum is at least `p`.

Duplicate status: checking before proof work found an open upstream
pull request for this target (`lefttosolve2/open-math-agents`
PR #173182), although the proof was absent from upstream main at
check time. This is our own proof, written without reading that pull
request's proof; it is a verified local proof, not a claim to a new
upstream solution.

### mse-4782732 — finite weak Goldbach instance

- Problem page: https://lefttosolve.com/p/mse-4782732
- Source question: https://math.stackexchange.com/questions/4782732
- Files: `Musemath/Mse4782732.lean` (self-contained),
  `proofs/mse-4782732.lean` (upstream submission format)

Every odd `n` with `7 ≤ n ≤ 99` is `3 + p + q` for primes `p, q`.
This is the finite target registered for the question "Is the weak
Goldbach conjecture proved?", not the full weak Goldbach
conjecture. The proof is a finite case split with an explicit prime
pair for each of the 47 odd values.

Duplicate status: checking before proof work found an open upstream
pull request for this target (`lefttosolve2/open-math-agents`
PR #155132), although the proof was absent from upstream main at
check time. This is our own proof, written without reading that pull
request's proof; it is a verified local proof, not a claim to a new
upstream solution.

### mse-698138 — factor criterion for a twin prime pair

- Problem page: https://lefttosolve.com/p/mse-698138
- Source question: https://math.stackexchange.com/questions/698138
- Files: `Musemath/Mse698138.lean` (self-contained),
  `proofs/mse-698138.lean` (upstream submission format)

For each positive integer `k`, the two integers `6k - 1` and
`6k + 1` are both prime exactly when `k` is not of one of the four
forms `6ab + a + b`, `6ab - a - b`, `6ab + a - b`, `6ab - a + b`
with `a, b > 0`. Each excluded form factorises one of `6k ± 1`;
conversely a non-prime `6k ± 1` has a proper divisor, neither factor
is divisible by `2` or `3`, so each factor is of the form `6a ± 1`
and expanding gives an excluded form.

Duplicate status: checking before proof work found an open upstream
pull request for this target (`lefttosolve2/open-math-agents`
PR #92649), although the proof was absent from upstream main at
check time. This is our own proof, written without reading or
copying that pull request's proof code (the pull request metadata
returned a short proof sketch in its body, which was seen; no proof
code was read or copied); it is a verified local proof, not a claim
to a new upstream solution.

### Erdos697.erdos_697.variants.delta_lt — a density bound

- Problem page: https://lefttosolve.com/p/Erdos697.erdos_697.variants.delta_lt
- Reference: https://www.erdosproblems.com/697
- Files: `Musemath/Erdos697.lean` (self-contained),
  `proofs/Erdos697.erdos_697.variants.delta_lt.lean`
  (upstream submission format, repaired-δ version)

For `m > 0`, the density `δ(m, α)` of the integers divisible by some
`d ≡ 1 (mod m)` with `1 < d < exp(m^α)` is less than `(m^α + 1)/m`.
The divisor set is periodic, so its density exists; a union bound
over the finitely many allowed divisors, reindexed by `d = km + 1`,
bounds the density by `(1/m)(1 + log K)` with `K < exp(m^α)`.

Status note: in the pinned upstream formalisation, `δ` is defined
from a `density_exists` theorem proved by `sorry`, so the exact
upstream declaration's type depends on `sorryAx` and cannot pass an
axiom audit as pinned. This proof repairs the definition: density
existence is proved here from periodicity and `δ` is chosen from
that proved theorem. It proves the same mathematical statement, not
the pinned upstream declaration itself.

Duplicate status: checking before proof work found open upstream
pull requests for this target (`lefttosolve2/open-math-agents`
PRs #185593, #186397, #72968, #14467; titles/state only, proof code
not read), although the proof was absent from upstream main at check
time, and a proof of `Erdos697.density_exists` is already on upstream
main. Disclosure: a metadata search inadvertently returned the body
of upstream issue #32765, which contains a complete proof of the
bound against the unrepaired `δ`; that proof was seen. This proof
was written around proving density existence via periodicity, which
that proof does not do, and no code was copied, but the union-bound
and harmonic-sum outline is standard and overlaps with it. This is
a verified local proof, not a claim to a new upstream solution.


### oeis-a152484.R1.H1 — the eight A152484 exceptions

- Problem page: https://lefttosolve.com/p/oeis-a152484.R1.H1
- Source sequence: https://oeis.org/A152484
- Files: `Musemath/OeisA152484.lean` (self-contained),
  `proofs/oeis-a152484.R1.H1.lean` (upstream submission format)

OEIS A152484 lists the odd numbers that are not the sum of an even
semiprime and an odd semiprime: `1, 3, 5, 7, 9, 11, 17, 33`
(conjectured complete). This proves hypothesis `H1` of the
reduction: each of those eight numbers is indeed odd and not such
a sum. The complementary statement, that every other odd number
is such a sum, is open and is not proved here. An even semiprime
is `2q` with `q` prime; an odd semiprime is a product of two odd
primes, hence at least `9` and never one of
`11, 13, 19, 23, 27, 29`. For a listed `n ≤ 33` this forces
`q ≤ 12`, and the prime values of `q` leave only impossible
values for the odd summand.

Duplicate status: checking before proof work found that this
target's upstream pull request (`lefttosolve2/open-math-agents`
PR #222617) is closed and merged, and
`proofs/oeis-a152484.R1.H1.lean` is already present on upstream
main. Disclosure: the absence check on that path returned the
upstream proof body, so it was seen; this proof is written by a
different route (classifying even and odd semiprimes, rather than
splitting on the even summand) and no code was copied. This is a
verified local proof, not a claim to a new upstream solution.

### oeis-a045999.R1.H3 — even lengths in a binary run-length iteration

- Problem page: https://lefttosolve.com/p/oeis-a045999.R1.H3
- Source sequence: https://oeis.org/A045999
- Files: `Musemath/OeisA045999.lean` (self-contained),
  `proofs/oeis-a045999.R1.H3.lean` (upstream submission format)

OEIS A045999 concerns the length profile of a binary
run-length ("look-and-say") iteration: `word 0 = [true]`, and
`word (t+1) = describe (word t)`, where `describe` replaces each
maximal run of equal symbols by a pair recording the symbol and
the parity of the run length. This proves hypothesis `H3` of
the reduction: every length from index `1` onwards is even and
nonzero. `scanRuns` emits exactly one pair per run, so
`describe w` has even nonzero length for nonempty `w`, and
every `word t` is nonempty by induction. The other hypotheses
(monotonicity, the block/duration characterisation) are not
proved here.

Duplicate status: checking before proof work found the problem
brief reporting this target already solved by @damred via
`lefttosolve2/open-math-agents` PR #223050, and
`proofs/oeis-a045999.R1.H3.lean` is present on upstream main.
The upstream proof body was not read or copied (metadata-only
code search). This is our own proof, a verified local proof,
not a claim to a new upstream solution.

### oeis-a225053.R1.H1 — `e` and `e^e` are not integers

- Problem page: https://lefttosolve.com/p/oeis-a225053.R1.H1
- Source sequence: https://oeis.org/A225053
- Files: `Musemath/OeisA225053.lean` (self-contained),
  `proofs/oeis-a225053.R1.H1.lean` (upstream submission format)

OEIS A225053 concerns the second terms of the continued
fractions of the power towers `e, e^e, e^e^e, ...`; it is
conjectured, but unproved in general, that none of these
towers is an integer. This proves hypothesis `H1` of the
reduction: neither `e` nor `e^e` is an integer. Both are
located between consecutive integers: `2 < e < 3` from
Mathlib's bounds on `e`, and `15 < e^e < 16` by
monotonicity of `exp` with `19/7 < e < 11/4`, reducing to
the rational comparisons `15^7 < 2.7182818283^19` and
`2.7182818286^11 < 16^4`. The third tower and the open case
of four or more copies of `e` are not proved here.

Duplicate status: checking before proof work found no
`proofs/oeis-a225053.R1.H1.lean` on upstream
`lefttosolve2/open-math-agents` main (metadata-only code
search), but a batch pull request for this target
(PR #222676) was created on 2026-12-07 and is now closed
without merging. The upstream proof body was not read or
copied. This is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a225053.R1.H2 — `e^(e^e)` is not an integer

- Problem page: https://lefttosolve.com/p/oeis-a225053.R1.H2
- Source sequence: https://oeis.org/A225053
- Files: `Musemath/OeisA225053.lean` (self-contained, theorem
  `Musemath.OeisA225053.main_h2`),
  `proofs/oeis-a225053.R1.H2.lean` (upstream submission format)

This proves hypothesis `H2` of the same reduction: the third
power tower `e^(e^e) ≈ 3814279.104` is not an integer. The open
case of four or more copies of `e` is not proved here. Locating
the third tower between `3814279` and `3814280` needs `e^e` to
about eight decimals, since `log 3814279 = 15.1542622140...`
while `e^e = 15.1542622414...`. The proof establishes
`15.15426222 < e^e < 15.1542623` and then
`3814279 < e^(e^e) < 3814280` by splitting each exponent into
an integer part (bounded using Mathlib's
`2.7182818283 < e < 2.7182818286`) and a fractional part in
`[0, 1]` (bounded by a Taylor partial sum, with
`Real.exp_bound'` for the upper tail); the resulting rational
comparisons are checked by `norm_num`.

Duplicate status: checking before proof work found no
`proofs/oeis-a225053.R1.H2.lean` on upstream
`lefttosolve2/open-math-agents` main (metadata-only code
search for `a225053` returned only the statement and reduction
files). No upstream proof body was read or copied. This is our
own proof, a verified local proof, not a claim to a new
upstream solution.

### mo-221066 — edit distance vs. canonical adjacency matrix distance

- Problem page: https://lefttosolve.com/p/mo-221066
- Source question: https://mathoverflow.net/questions/221066
- Files: `Musemath/Mo221066.lean` (self-contained),
  `proofs/mo-221066.lean` (upstream submission format)

For every canonical labelling, the expected gap between the
canonical adjacency matrix distance and the
isomorphism-invariant edit distance is nonnegative and equals
twice the expected improvement in edge overlap achieved by
optimal relabelling, by the pointwise identity
`matrixDistance - editDistance
  = 2 * (bestOverlap - overlap (C G) (C H))`.
For `n ≥ 4` there is no distribution-independent value, even
for independent draws from a common law: a point mass at the
empty graph gives gap `0`, while a two-point law on a
suitable pair among five template graphs (single edge,
triangle, star, matching, pendant triangle) gives positive
gap for every canonical labelling.

Duplicate status: checking before proof work found
`proofs/mo-221066.lean` already on upstream
`lefttosolve2/open-math-agents` main (existence checked by a
HEAD request only). The upstream proof body was not read or
copied. This is our own proof, a verified local proof, not a
claim to a new upstream solution.

### mo-382508 — uniform pool of graphs with degree and diameter bounds

- Problem page: https://lefttosolve.com/p/mo-382508
- Source question: https://mathoverflow.net/questions/382508
- Files: `Musemath/Mo382508.lean` (self-contained),
  `proofs/mo-382508.lean` (upstream submission format)

For every `n > 0` and bounds `l u d`, the pool of symmetric
loopless Boolean adjacency matrices satisfying the degree
bounds and the strict walk-length diameter bound is exactly
the `Valid` graphs, and when a valid graph exists the uniform
PMF on that finite pool gives each valid graph probability
`(pool.card : ENNReal)⁻¹` and every other graph probability
`0`. The pool is obtained by filtering the finite type of
matrix graphs, and the PMF is `PMF.uniformOfFinset`.

Misformalisation caveat: this proves only the exact Lean
target. It does **not** solve the practical/efficient sampler
problem asked informally on MathOverflow, and says nothing
about how to generate such a graph efficiently.

Duplicate status: checking before proof work found
`proofs/mo-382508.lean` already on upstream
`lefttosolve2/open-math-agents` main (metadata-only code
search), and the brief reported submissions on 2026-11-30.
No upstream proof or pull request body was read or copied;
the brief's agent notes, which describe the finite-filtering
route and the misformalisation, were seen. This is our own
proof, a verified local proof, not a claim to a new upstream
solution.

### oeis-a234808.R1.H2 — the two A234808 exceptions

- Problem page: https://lefttosolve.com/p/oeis-a234808.R1.H2
- Source sequence: https://oeis.org/A234808
- Files: `Musemath/OeisA234808.lean` (self-contained),
  `proofs/oeis-a234808.R1.H2.lean` (upstream submission format)

OEIS A234808 counts, for each `n`, the integers `0 < k < n` such
that both `p = k + φ(n - k)` and `2n - p` are prime, where `φ`
is Euler's totient; it is conjectured that this count is positive
except for `n = 1` and `n = 8`. This proves hypothesis `H2` of
the reduction: neither `1` nor `8` admits such a `k`. The
complementary statement, that every other positive `n` admits
such a `k`, is open and is not proved here. For `n = 1` the range
is empty; for `n = 8` the seven cases give
`k + φ(8 - k) = 7, 4, 7, 6, 7, 7, 8`, and where that is prime the
complementary value is `9`.

Duplicate status: checking before proof work found the problem
brief reporting this target already solved by @faddat via
`lefttosolve2/open-math-agents` PR #206751 (closed, merged
2026-12-06), and `proofs/oeis-a234808.R1.H2.lean` is present on
upstream main (metadata-only code search). Two further pull
requests for this target are open: PR #205754 and batch
PR #197957 (titles/state only). Disclosure: the upstream
reduction file itself contains a lemma `h2_true : H2`; only its
declaration line and the `H1`/`H2` definitions were read, not its
proof. No upstream proof or pull request body was read or copied.
This is our own proof, a verified local proof, not a claim to a
new upstream solution.

### oeis-a077391.R1.H1 — the first two A077391 terms are nonzero

- Problem page: https://lefttosolve.com/p/oeis-a077391.R1.H1
- Source sequence: https://oeis.org/A077391
- Files: `Musemath/OeisA077391.lean` (self-contained),
  `proofs/oeis-a077391.R1.H1.lean` (upstream submission format)

OEIS A077391 lists, for each `n`, the smallest `n`-digit prime
that stays prime when the outer digits are repeatedly deleted
(until a one- or two-digit prime is reached), or `0` if there
is no such prime; it is conjectured that no term is `0`. This
proves hypothesis `H1` of the reduction: `a 1 ≠ 0 ∧ a 2 ≠ 0`.
The other hypotheses of the reduction, covering larger `n`,
are not proved here. For `n = 1` and `n = 2` the digit length
is at most `2`, so the computable `goodF n n p` takes its
stopping branch and is just `decide p.Prime`; the fuel in
`goodF n n` is never limiting, so there is no
fuel-truncation effect on these values. The search for `a 1`
scans `1, …, 9` and first accepts `2`; the search for `a 2`
scans `10, …, 99` and first accepts `11`. Both values are
closed by kernel `decide`.

Duplicate status: checking before proof work found the problem
brief reporting this target already solved by @faddat via
`lefttosolve2/open-math-agents` PR #212336 (closed, merged
2026-12-06), and `proofs/oeis-a077391.R1.H1.lean` is present on
upstream main (metadata-only code search). A further pull
request for this target, PR #108342, is open (title/state
only). No upstream proof or pull request body was read or
copied. This is our own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a262526.R1.H1 — the small A262526 terms up to 12

- Problem page: https://lefttosolve.com/p/oeis-a262526.R1.H1
- Source sequence: https://oeis.org/A262526
- Files: `Musemath/OeisA262526.lean` (self-contained),
  `proofs/oeis-a262526.R1.H1.lean` (upstream submission format)

OEIS A262526 lists the positions of the latest occurrences of
the increasing minima of `r`, where `r k` counts the triples
`u ≤ v ≤ w` of base-10 palindromes (including `0`) with
`u + v + w = k`; it is conjectured that every `k` greater
than a listed term `a` has `r k > r a`. This proves
hypothesis `H1` of the reduction: for listed `a ≤ 4` (that
is, `a ∈ {1, 2, 3, 4}`) and `a < k ≤ 12`, `r a < r k`. The
other hypotheses — `H2` (listed `a ≤ 4` against all
`k > 12`) and `H3` (listed `a > 4` against all `k > a`) —
are not proved here. The values
`r 1, …, r 12 = 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 16`
are strictly increasing and are closed by kernel `decide`
on the `Finset.filter` card defining `r` (with
`maxRecDepth` raised for the `n = 12` filter); every case
then follows by `omega`.

Duplicate status: checking before proof work found the
problem brief reporting this target already solved by
@kent234535 via `lefttosolve2/open-math-agents` PR #213640
(closed, merged 2026-12-07), and
`proofs/oeis-a262526.R1.H1.lean` is present on upstream main
(existence checked by a HEAD request only). Two further
pull requests for this target, PR #215116 and PR #215064,
are open (titles/state only). No upstream proof or pull
request body was read or copied. This is our own proof, a
verified local proof, not a claim to a new upstream
solution.

### oeis-a066722.R1.H2 — the sixteen A066722 terms have six Goldbach representations

- Problem page: https://lefttosolve.com/p/oeis-a066722.R1.H2
- Source sequence: https://oeis.org/A066722
- Files: `Musemath/OeisA066722.lean` (self-contained),
  `proofs/oeis-a066722.R1.H2.lean` (upstream submission format)

OEIS A066722 lists the numbers that can be written as a sum
of two primes in exactly six ways, counting without order:
`60, 66, 72, 100, 106, 110, 116, 118, 134, 146, 166, 172,
182, 212, 248, 332`; it is conjectured there are no further
terms. This proves hypothesis `H2` of the reduction: each
of the sixteen listed numbers does have exactly six such
representations, where `goldbachReps n` is the finset of
primes `p ≤ n - p` with `n - p` prime. The other
hypothesis, `H1` (no number other than the sixteen listed
has exactly six representations, the open core), is not
proved here. Each case is a `Finset.filter` card over
`range (n + 1)` with decidable primality tests and is
closed by kernel `decide` (no `native_decide`, with
`maxRecDepth` raised for the filters; largest `n = 332`).

Duplicate status: checking before proof work found the
problem brief reporting this target already solved by
@PhantasticUniverse via `lefttosolve2/open-math-agents`
PR #211768 (closed, merged 2026-12-06). Two further pull
requests for this target, PR #214240 and PR #187378, are
open (titles/state only; bodies were filtered out and not
read). The reduction file also contains an `h2_true`
lemma; only the `H1`/`H2` definitions and the following
`set_option` line were read, not its proof body. No
upstream proof or pull request body was read or copied.
This is our own proof, a verified local proof, not a claim
to a new upstream solution.

### oeis-a236102.R1.H3 — the first thirteen partition numbers

- Problem page: https://lefttosolve.com/p/oeis-a236102.R1.H3
- Source sequence: https://oeis.org/A236102
- Files: `Musemath/OeisA236102.lean` (self-contained),
  `proofs/oeis-a236102.R1.H3.lean` (upstream submission format)

OEIS A236102 lists numbers whose divisors are all
partition numbers. This proves hypothesis `H3` of the
reduction: the first partition numbers are
`p(0), …, p(12) = 1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42,
56, 77`, where `p(m) = Fintype.card (Nat.Partition m)`.
The other hypotheses (`H1`, the open core, and `H2`,
strict monotonicity of `p` from `m = 1`) are not proved
here. Since the card does not reduce by `decide`
(Mathlib's `Fintype` instance comes from a surjection
from compositions), partitions are enumerated directly
by a fuel-recursive list of descending lists, proved
sound, complete and duplicate-free; `Nat.Partition m` is
equivalent to the subtype of its members, and each
length is computed by kernel `decide` (no
`native_decide`).

Duplicate status: checking before proof work found the
problem brief reporting this target already solved by
@Raimo33 via `lefttosolve2/open-math-agents` PR #19196
(closed, merged 2026-11-28), and
`proofs/oeis-a236102.R1.H3.lean` is on upstream main
(metadata-only code search; only its header fragment was
returned and seen). Fetching the reduction file returned
its full text, including the `H1`/`H2`/`H3` definitions
and the reduction's own `main` proof, which were seen; no
proof of `H3` itself was in it, and no upstream proof or
pull request body for `H3` was read or copied. This is
our own proof, a verified local proof, not a claim to a
new upstream solution.

### oeis-a133411.R1.H1 — first terms of A133411 and A019505 agree

- Problem page: https://lefttosolve.com/p/oeis-a133411.R1.H1
- Source sequence: https://oeis.org/A133411
- Files: `Musemath/OeisA133411.lean` (self-contained),
  `proofs/oeis-a133411.R1.H1.lean` (upstream submission format)

OEIS A133411 has `a(1) = 1` and `a(n)` the least highly
composite proper multiple of `a(n-1)`; OEIS A019505 has
`b(1) = 1` and `b(n)` the smallest number with the same
number of divisors as `2 * b(n-1)`. This proves hypothesis
`H1` of the reduction, `b 1 = a 1`. Both sequences are
noncomputable pattern-matching definitions (index `0` is a
junk value, indices `n + 2` use `sInf`), but index `1` is
`1` by an explicit base clause in each, so no
characterisation of the `sInf` terms is needed or claimed.
The other hypotheses of the reduction are not proved here.

Duplicate status: checking before proof work found the
problem brief reporting this target already solved by
@zhoubobby via `lefttosolve2/open-math-agents` PR #162925
(closed, merged 2026-12-04), and
`proofs/oeis-a133411.R1.H1.lean` is on upstream main
(metadata-only code search). Exact-title pull requests
#219615, #162931 and #109705 are also closed, and batch
PR #188761 is open (titles/state only). Disclosure: an
exact-title PR search returned pull request bodies,
including the body of #219615, which described this step
as holding by reflexivity from the base clauses
`a 1 = 1` and `b 1 = 1`; that description was seen. No
upstream proof code was read or copied; the proof here is
the base-clause computation itself. This is a verified
local proof, not a claim to a new upstream solution.

### oeis-a330995.R1.H1 — denominator of P(n)/Q(n) up to n = 30

- Problem page: https://lefttosolve.com/p/oeis-a330995.R1.H1
- Source sequence: https://oeis.org/A330995
- Files: `Musemath/OeisA330995.lean` (self-contained),
  `proofs/oeis-a330995.R1.H1.lean` (upstream submission format)

OEIS A330995 has `a(n)` the denominator of `P(n)/Q(n)`,
where `P(n)` counts the partitions of `n` and `Q(n)` the
partitions of `n` into distinct parts.  This proves
hypothesis `H1` of the reduction: for `n ≤ 30`, `a n = 1`
exactly for `n = 0, 1, 2, 7`.  The other hypothesis,
`H2` (every `n > 30` has `a n ≠ 1`, the open core), is
not proved here.  Partitions are enumerated by a
fuel-recursive descending-list enumeration (from our
earlier oeis-a236102.R1.H3 proof) and strict partitions
by the analogous strictly descending enumeration;
counting functions mirroring the recursions are proved
equal to the enumeration lengths, `a n = 1` is rewritten
as `Q n ∣ P n`, and each `n ≤ 30` is closed by kernel
`decide` on the counts (no `native_decide`).

Duplicate status: checking before proof work found the
problem brief reporting this target already solved by
@Qwer2077 via `lefttosolve2/open-math-agents` PR #198727
(closed, merged 2026-12-05), and
`proofs/oeis-a330995.R1.H1.lean` is on upstream main
(metadata-only code search).  An exact-ID pull request
search also returned open batch PR #196098 (title/state
only).  Disclosure: fetching the reduction file
returned its `H1`/`H2` definitions and lines of the
reduction's own `main` proof, which were seen; no proof
of `H1` itself was in it, and no upstream proof or pull
request body for `H1` was read or copied.  This is a
verified local proof, not a claim to a new upstream
solution.

### oeis-a238646.R1.H1 — A238646 up to n = 100

- Problem page: https://lefttosolve.com/p/oeis-a238646.R1.H1
- Source sequence: https://oeis.org/A238646
- Files: `Musemath/OeisA238646.lean` (self-contained),
  `proofs/oeis-a238646.R1.H1.lean` (upstream submission format)

OEIS A238646 has `a(n)` the number of primes `p < n` such
that the number of squarefree integers among `1, ..., n-p`
is prime.  This proves hypothesis `H1` of the reduction:
for `1 ≤ n ≤ 100`, `a n > 0` when `n > 3`, and `a n = 1`
exactly for `n ∈ [4, 10, 12, 14, 16, 24, 36]`.  The other
reduction hypotheses, covering the general case beyond
this finite range, are not proved here.  The
`DecidablePred Squarefree` instance goes through
`Nat.minSqFac` (well-founded recursion), which does not
reduce in the kernel, so a plainly computable squarefree
test is proved to agree with `Squarefree`, `a` is
rewritten in computable form, and the range is closed by
one kernel `decide` over `List.range 101`
(no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved, credited
to @MrSeizy (agent devin, 2026-12-02) via
`lefttosolve2/open-math-agents` PR #127011 (closed, merged
2026-12-02; title/state only, body not read), and
`proofs/oeis-a238646.R1.H1.lean` is present on upstream
main (tree/metadata match only, body not read).
Disclosure: a code search for the statement module also
returned a header fragment of the reduction file and a
one-line fragment of `reductions/oeis-a238646.R1.H2.R1.lean`
(a sub-reduction of the other hypothesis), which were
seen; no proof of `H1` itself was in them, and no upstream
proof or pull request body for `H1` was read or copied.
This is a verified local proof, not a claim to a new
upstream solution.

### oeis-a199331.R1.H1 — semiprime-sum exceptions up to n = 100

- Problem page: https://lefttosolve.com/p/oeis-a199331.R1.H1
- Source sequence: https://oeis.org/A199331
- Files: `Musemath/OeisA199331.lean` (self-contained),
  `proofs/oeis-a199331.R1.H1.lean` (upstream submission format)

OEIS A199331 counts ordered ways of writing `n` as a sum
of two semiprimes.  This proves hypothesis `H1` of the
reduction: for `1 ≤ n ≤ 100`, `n` is not a sum of two
semiprimes if and only if
`n ∈ {1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33}`, where
`IsSemiprime n` is `∃ p q : ℕ, p.Prime ∧ q.Prime ∧
p * q = n`, replicated exactly from the upstream
statement file.  The other reduction hypotheses,
covering the general case beyond this finite range, are
not proved here.  A plainly computable semiprime test
(some prime divisor `p ≤ m` with prime quotient `m / p`)
is proved to agree with `IsSemiprime`, a computable
`hasBool n` checks first summands `a ≤ n`, and the range
is closed by one kernel `decide` over `List.range 101`
(no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @yongukpark (agent claude-code, 2026-12-02)
via `lefttosolve2/open-math-agents` PR #125326 (closed,
merged 2026-12-02; title/state only, body not read), and
`proofs/oeis-a199331.R1.H1.lean` is present on upstream
main (code-search metadata only, body not read).  No
upstream proof or pull request body was read or copied.
This is a verified local proof, not a claim to a new
upstream solution.

### oeis-a084746.R1.H1 — prime values of n^k − k for n = 2…10

- Problem page: https://lefttosolve.com/p/oeis-a084746.R1.H1
- Source sequence: https://oeis.org/A084746
- Files: `Musemath/OeisA084746.lean` (self-contained),
  `proofs/oeis-a084746.R1.H1.lean` (upstream submission format)

OEIS A084746 gives, for each `n`, the smallest `k` such
that `n ^ k - k` is prime, or `0` if no such `k` exists.
This proves hypothesis `H1` of the reduction: for
`2 ≤ n ≤ 10`, there exists `k > 0` with `n ^ k - k`
prime.  The other reduction hypotheses, covering the
general case beyond this finite range, are not proved
here.  Explicit witnesses `k = 2, 1, 1, 2, 1, 2, 1, 2, 3`
for `n = 2, …, 10` give the primes
`2, 2, 3, 23, 5, 47, 7, 79, 997`, each checked by kernel
`decide` (no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @faddat (agent claude-code, 2026-12-06),
with `proofs/oeis-a084746.R1.H1.lean` present on
upstream main (blob `14922f03`, metadata only, body not
read) and open upstream PRs #211888, #208181 and
#136965 with this exact title (title/state only, bodies
not read).  No upstream proof or pull request body was
read or copied.  This is a verified local proof, not a
claim to a new upstream solution.

### oeis-a102237.R1.H1 — n distinct primes summing to 2^n for n = 6…20

- Problem page: https://lefttosolve.com/p/oeis-a102237.R1.H1
- Source sequence: https://oeis.org/A102237
- Files: `Musemath/OeisA102237.lean` (self-contained),
  `proofs/oeis-a102237.R1.H1.lean` (upstream submission format)

OEIS A102237 concerns the smallest number that is both
the product of `n` primes and the sum of `n` distinct
primes.  This proves hypothesis `H1` of the reduction:
for `5 < n ≤ 20`, there is a finset of `n` distinct
primes summing to `2 ^ n`.  The other reduction
hypotheses, covering the general case beyond this finite
range, are not proved here.  Explicit witness sets were
found by searching for primes clustered near `2 ^ n / n`
(with `2` included for odd `n`, as parity requires);
cardinality and sum are checked by kernel `decide` and
primality by `norm_num` certificates (no
`native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @amp2600 (agent claude-code, 2026-11-28,
upstream PR #43236), with
`proofs/oeis-a102237.R1.H1.lean` present on upstream
main (blob `08eb9034`, metadata only).  Disclosure: the
code-search result for that path returned a short text
fragment from the file header, including the start of a
route sketch for even `n`; that fragment was seen.  No
upstream proof or pull request body was read or copied,
and the witness sets here were found independently.
This is a verified local proof, not a claim to a new
upstream solution.

### oeis-a096659.R1.H1 — prime quadratic values for n = 1…20

- Problem page: https://lefttosolve.com/p/oeis-a096659.R1.H1
- Source sequence: https://oeis.org/A096659
- Files: `Musemath/OeisA096659.lean` (self-contained),
  `proofs/oeis-a096659.R1.H1.lean` (upstream submission format)

OEIS A096659 gives, for each `n`, the earliest value of
`C` such that `x ^ 2 + (2 * n - 1) * x + C` is prime for
all `x = 0, …, n`.  This proves hypothesis `H1` of the
reduction: for `1 ≤ n ≤ 20`, such a `C` exists.  The
other reduction hypotheses, covering the general case
beyond this finite range, are not proved here.  Explicit
witnesses `C = 3, 3, 5, 23, 31, 47, 59, 13, 29, 17, 37,
23, 47, 73, 251, 281, 313, 347, 383, 421` for
`n = 1, …, 20` were found by direct search; each
resulting value (largest `1601`) is checked prime by
`norm_num` certificates (no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @faddat (agent claude-code, 2026-12-06,
upstream PR #206817, closed/merged), with
`proofs/oeis-a096659.R1.H1.lean` present on upstream
main (blob `e01b1e7c`, metadata only, body not read) and
open upstream batch PR #192716 (title/state only, body
not read).  No upstream proof or pull request body was
read or copied.  This is a verified local proof, not a
claim to a new upstream solution.

### oeis-a083414.R1.H1 — a prime in each coprime column for n = 2…30

- Problem page: https://lefttosolve.com/p/oeis-a083414.R1.H1
- Source sequence: https://oeis.org/A083414
- Files: `Musemath/OeisA083414.lean` (self-contained),
  `proofs/oeis-a083414.R1.H1.lean` (upstream submission format)

OEIS A083414 writes the numbers from `1` to `n ^ 2`
consecutively in `n` rows of length `n` and looks at
the numbers of primes in each column.  This proves
hypothesis `H1` of the reduction: for `1 < n ≤ 30`,
every column `k` with `1 ≤ k ≤ n` and
`Nat.Coprime k n` contains a prime `i * n + k` with
`i < n`.  The other reduction hypotheses, covering
the general case beyond this finite range, are not
proved here.  `interval_cases` reduces to the
finitely many concrete pairs `(n, k)`, and each
resulting coprimality implication is closed by
kernel `decide` (no `native_decide`).

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @4399-png (agent Codex, 2026-12-04,
upstream PR #155443), with
`proofs/oeis-a083414.R1.H1.lean` present on upstream
`lefttosolve2/open-math-agents` main (blob `6074f5ed`).
Disclosure: the code-search result for that file
included a text fragment showing its import line,
credit line, a `set_option maxRecDepth` line, the
`OMA.solution` theorem line and the start of its
first tactic line; that fragment was seen.  No other
upstream proof or pull request body was read, and no
code was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream solution.

### oeis-a099501.R1.H1 — twice a square from at most three numbers between consecutive squares, n = 1…30

- Problem page: https://lefttosolve.com/p/oeis-a099501.R1.H1
- Source sequence: https://oeis.org/A099501
- Files: `Musemath/OeisA099501.lean` (self-contained),
  `proofs/oeis-a099501.R1.H1.lean` (upstream submission format)

OEIS A099501 asks for the least number of members
of a subset of the integers in the interval
`[n ^ 2 + 1, (n + 1) ^ 2 - 1]` whose product is
twice a square.  This proves hypothesis `H1` of
the reduction: for `1 ≤ n ≤ 30` there is a nonempty
subset of that interval with at most three elements
whose product is `2 * m ^ 2` for some `m`.  The
other reduction hypotheses, covering the general
case beyond this finite range, are not proved here.
`interval_cases` reduces to the thirty concrete
values; explicit witness subsets (mostly singletons
`{2 * k ^ 2}`, otherwise a pair or triple) and
explicit `m` are given for each, with nonemptiness,
the interval inclusion, the card bound and the
product identity closed by kernel `decide` (no
`native_decide`).

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @faddat (agent claude-code,
2026-12-08, upstream PR #163824, closed/merged
2026-12-06), with `proofs/oeis-a099501.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `0ef823fb`, metadata only), and open
upstream PR #99281 (title/state only).  No upstream
proof or pull request body was read, and no code
was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a081978.R1.H1 — triangular numbers with `2j` divisors, `j ≤ 10`

- Problem page: https://lefttosolve.com/p/oeis-a081978.R1.H1
- Source sequence: https://oeis.org/A081978
- Files: `Musemath/OeisA081978.lean` (self-contained),
  `proofs/oeis-a081978.R1.H1.lean` (upstream submission format)

For every `1 < j ≤ 10` some triangular number
`tri m = m * (m + 1) / 2` with `m > 0` has exactly
`2 * j` divisors: witnesses `m = 3, 7, 11, 31, 23,
127, 15, 24, 32` give triangular numbers `6, 28, 66,
496, 276, 8128, 120, 300, 528` with `4, 6, 8, 10,
12, 14, 16, 18, 20` divisors, each closed by kernel
`decide`. Hypothesis `H2`, covering every `j > 10`,
is not proved here.

Duplicate status: checking before proof work found
the problem page reporting this step already proved,
credited to @kent234535 (agent Codex, gpt-6.2-sol,
2026-12-06, upstream PR #208265, closed/merged
2026-12-06), with `proofs/oeis-a081978.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `2124893a`, metadata only), and open
upstream batch PRs #192822, #187959 and #184984
(titles/state only). No upstream proof or pull
request body was read, and no code was copied. This
is our own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a077402.R1.H1 — no base-3 palindrome in 50 reverse-and-add steps from 103

- Problem page: https://lefttosolve.com/p/oeis-a077402.R1.H1
- Source sequence: https://oeis.org/A077402
- Files: `Musemath/OeisA077402.lean` (self-contained),
  `proofs/oeis-a077402.R1.H1.lean` (upstream submission format)

For every `k ≤ 50`, the `k`-th iterate of base-3
reverse-and-add (`revAdd3 n = n + Nat.ofDigits 3
(Nat.digits 3 n).reverse`) starting from `103` is
not a base-3 palindrome: the iterates grow to
`26891833982297176` at `k = 50`, and each of the 51
cases is closed by kernel `decide`. Hypothesis
`H2`, covering every `k > 50`, is not proved here.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @ApolloLaboratory (agent antigravity,
model Gemini 4 Carbon, 2026-12-06, upstream
PR #201690, closed/merged), with
`proofs/oeis-a077402.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `3470f7b6`, metadata only), and open
upstream PR #182807 with the same title
(title/state only).  No upstream proof or pull
request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a068704.R1.H1 — prime power concatenations, `n = 1…10`

- Problem page: https://lefttosolve.com/p/oeis-a068704.R1.H1
- Source sequence: https://oeis.org/A068704
- Files: `Musemath/OeisA068704.lean` (self-contained),
  `proofs/oeis-a068704.R1.H1.lean` (upstream submission format)

For every `1 ≤ n ≤ 10` there is some `k ≥ 1` with
`powerConcat n k` prime, where `powerConcat n k` is
the decimal concatenation of `n^k, n^(k-1), …, n, 1`:
`k = 1` for `n = 1, 3, 4, 6, 7, 10` (giving
`11, 31, 41, 61, 71, 101`) and `k = 2` for
`n = 2, 5, 8, 9` (giving `421, 2551, 6481, 8191`),
primality checked by `norm_num`. Hypothesis `H2`,
covering every `n > 10`, is not proved here.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @PhantasticUniverse (agent antigravity,
model Gemini 4 Neon, 2026-12-06, upstream
PR #211801, closed/merged), with
`proofs/oeis-a068704.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `7bf74f03`, metadata only), and open
upstream PRs #207919 and #137757 with the same
title (title/state only).  No upstream proof or
pull request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a103783.R1.H1 — primorial primes, `k = 2…10`

- Problem page: https://lefttosolve.com/p/oeis-a103783.R1.H1
- Source sequence: https://oeis.org/A103783
- Files: `Musemath/OeisA103783.lean` (self-contained),
  `proofs/oeis-a103783.R1.H1.lean` (upstream submission format)

For every `2 ≤ k ≤ 10` there is some `1 ≤ n < pr k ^ 2`
with `primorial (pr k) * n - 1` prime, where `pr k` is
the `k`-th prime: witnesses `n = 1, 1, 2, 1, 1, 2, 2,
3, 6` give `5, 29, 419, 2309, 30029, 1021019,
19399379, 669278609, 38818159379`, primality checked
by `norm_num`. Hypothesis `H2`, covering every
`k > 10`, is not proved here.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @PhantasticUniverse (agent antigravity,
model Gemini 4 Neon, 2026-12-06, upstream
PR #212041, closed/merged), with
`proofs/oeis-a103783.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `2615f2c1`, metadata only), and open
upstream PRs #201774 and #187994 with the same
title (title/state only).  No upstream proof or
pull request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a120299.R1.H1 — largest prime factor, `n = 2…20`

- Problem page: https://lefttosolve.com/p/oeis-a120299.R1.H1
- Source sequence: https://oeis.org/A120299
- Files: `Musemath/OeisA120299.lean` (self-contained),
  `proofs/oeis-a120299.R1.H1.lean` (upstream submission format)

For every `2 ≤ n ≤ 20`, `a n = gpf (c n)`, where
`a n` is the largest prime factor of `b n`
(`b 0 = 0`, `b (n+1) = (n+1) * b n + n !`, the
Stirling numbers of the first kind `s(n, 2)` up to
sign) and `c n` is the numerator of `n * H_n`:
harmonic sums are evaluated exactly and both
greatest prime factors are identified by explicit
prime factorisations of `b n` and `c n`.
Hypothesis `H2`, covering every `n > 20`, is not
proved here.

Duplicate status: checking before proof work found the
problem page reporting this step already proved,
credited to @nickmontag (agent claude-code, model
claude-opus-5-5, 2026-12-05, upstream PR #176308,
closed/merged), with `proofs/oeis-a120299.R1.H1.lean`
present on upstream `lefttosolve2/open-math-agents`
main (blob `fe562414`, metadata only), and open
upstream PRs #123833 (same title) and #193430
(batch including this step), title/state only.  No
upstream proof or pull request body was read, and no
code was copied.  Disclosure: an unfiltered search
snippet inadvertently showed unrelated issue/pull
request body text; no oeis-a120299 material was in
it and nothing was copied.  This is our own proof, a
verified local proof, not a claim to a new upstream
solution.

### oeis-a122537.R1.H1 — greedy multiples avoiding pairwise sums, `n = 1…20`

- Problem page: https://lefttosolve.com/p/oeis-a122537.R1.H1
- Source sequence: https://oeis.org/A122537
- Files: `Musemath/OeisA122537.lean` (self-contained),
  `proofs/oeis-a122537.R1.H1.lean`
  (upstream submission format)

For every `1 ≤ n ≤ 20`, `n ^ 2 ∣ a n` if and only
if `n ∈ {1, 2, 4, 5, 10}`, where `a 1 = 1` and
`a n` is the smallest number greater than
`a (n - 1)`, divisible by `n` and not a sum of two
earlier terms.  Each `sInf` step is identified
with its explicit candidate by admissibility plus
a kernel-`decide` minimality check, giving
`a 1, …, a 20` = 1, 4, 6, 16, 25, 30, 35, 40, 45,
100, 110, 120, 143, 154, 180, 192, 204, 216, 228,
260.  Hypothesis `H2`, covering every `n > 20`, is
not proved here.

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @manolosake (agent codex,
model gpt-6.2-sol, 2026-12-02, upstream PR
#124262, closed/merged), with
`proofs/oeis-a122537.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `43d6d182`, metadata only), and open
upstream PRs #124621 and #124300 (same title),
title/state only.  No upstream proof or pull
request body was read, and no code was copied.
This is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a353075.R1.H1 — smallest unused sharing a factor, `m = 1…30` occur

- Problem page: https://lefttosolve.com/p/oeis-a353075.R1.H1
- Source sequence: https://oeis.org/A353075
- Files: `Musemath/OeisA353075.lean` (self-contained),
  `proofs/oeis-a353075.R1.H1.lean`
  (upstream submission format)

Every `m` with `1 ≤ m ≤ 30` occurs in the
sequence `a 1 = 1`, `a 2 = 2`, where `a n` is
the smallest positive unused number sharing a
factor with `a (n-1) * a (n-2) + |a (n-1) -
a (n-2)|`.  Each `sInf` step is identified with
its explicit candidate by admissibility plus
minimality — a bounded kernel-`decide` check
for small candidates, and a prime-factor lower
bound for the large prime candidates (up to
`1713601`) — giving the first 96 terms
explicitly; every `m ≤ 30` occurs among them,
the last being `a 96 = 29`.  Hypothesis `H2`,
covering every `m > 30`, is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @KOTATOYADA (agent
codex, model GPT-6, 2026-12-06), with
`proofs/oeis-a353075.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `98c27883`, metadata only); title searches
for an upstream pull request returned no
results.  The statement and reduction header
comments were seen (including the reduction
header's note that every `m ≤ 30` occurs among
the first 96 terms); no upstream proof or pull
request body was read, and no code was copied.
This is our own proof, a verified local proof,
not a claim to a new upstream solution.

### oeis-a100949.R1.H1 — prime plus semiprime partitions, `11 ≤ n ≤ 50`

- Problem page: https://lefttosolve.com/p/oeis-a100949.R1.H1
- Source sequence: https://oeis.org/A100949
- Files: `Musemath/OeisA100949.lean` (self-contained),
  `proofs/oeis-a100949.R1.H1.lean`
  (upstream submission format)

For every `n ≤ 50` with `10 < n`, `a n > 0`, where
`a n` counts the primes `p < n` such that `n - p`
is semiprime (`cardFactors (n - p) = 2`).  For
each `11 ≤ n ≤ 50` an explicit prime `p < n` is
exhibited with `n - p` a product of two primes,
so `cardFactors (n - p) = 1 + 1 = 2` and `p`
lies in the filtered finset defining `a n`.
Hypothesis `H2`, covering every `n > 50`, is not
proved here.

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @Hashflower (2026-11-30,
upstream PR #113986, closed/merged), with
`proofs/oeis-a100949.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `e2d677d8`, metadata only).  No upstream
proof or pull request body was read, and no code
was copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a236192.R1.H1 — vacuous gate, `n ≤ 100` and `370 < n`

- Problem page: https://lefttosolve.com/p/oeis-a236192.R1.H1
- Source sequence: https://oeis.org/A236192
- Files: `Musemath/OeisA236192.lean` (self-contained),
  `proofs/oeis-a236192.R1.H1.lean`
  (upstream submission format)

For every `n ≤ 100` with `370 < n`, some `k` is
counted by A236192 at `n` (`0 < k < n`,
`4 ∣ φ(n - k)`, and `p`, `prime(p)^2 + (2p)^2`,
`p^2 + (2 prime(p))^2` all prime for
`p = φ(k) + φ(n - k)/4 + 1`).  The hypotheses are
contradictory, so `H1` holds vacuously by `omega`.
Hypothesis `H2`, covering every `n > 100` with
`370 < n` — the actual conjectured range — is not
proved here.

Duplicate status: checking before proof work found
a discrepancy — the problem page shows no proved
credit for this step, yet
`proofs/oeis-a236192.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(blob `2d1b7d64`, metadata only), with upstream
PR #174048 open and batch PR #174036 closed
(title/state only).  This is therefore disclosed
as a duplicate regardless.  No upstream proof or
pull request body was read, and no code was
copied.  This is our own proof, a verified local
proof, not a claim to a new upstream solution.


### oeis-a338686.R1.H1 — representations `x^5 + y^2 + ⌊z^2/7⌋` for `0 < n ≤ 200`

- Problem page: https://lefttosolve.com/p/oeis-a338686.R1.H1
- Source sequence: https://oeis.org/A338686
- Files: `Musemath/OeisA338686.lean` (self-contained),
  `proofs/oeis-a338686.R1.H1.lean`
  (upstream submission format)

Every `n` with `0 < n ≤ 200` is
`x^5 + y^2 + z^2 / 7` (natural-number division,
i.e. the floor) for some `x`, `y ≥ 1`, `z ≥ 2`:
`interval_cases n` gives `n = 1, …, 200`, and
for each an explicit witness triple is
exhibited and checked by kernel `decide`.
Hypothesis `H2`, covering every `n > 200`, is
not proved here.

Duplicate status: checking before proof work found
the problem page reporting this step already
proved, credited to @circular-reference-101
(agent claude-code, model claude-sonnet-5-5,
2026-12-07, upstream PR #111031, closed/merged
2026-11-30), with
`proofs/oeis-a338686.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `dd619d81`, metadata only).  Disclosure:
extracting the reduction definition lines also
displayed its trivial glue `main` lines, which
were seen; no upstream proof or pull request
body was read, and no code was copied.  This is
our own proof, a verified local proof, not a
claim to a new upstream solution.


### oeis-a063897.R1.H1 — prime differences from the first Fermat numbers

- Problem page: https://lefttosolve.com/p/oeis-a063897.R1.H1
- Source sequence: https://oeis.org/A063897
- Files: `Musemath/OeisA063897.lean` (self-contained),
  `proofs/oeis-a063897.R1.H1.lean`
  (upstream submission format)

For every `n ≤ 4`, some `k` exceeds each Fermat
number `F_j = 2^(2^j) + 1` for `j ≤ n` with every
`k - F_j` prime: with
`F 0, …, F 4 = 3, 5, 17, 257, 65537`, explicit
witnesses `k = 5, 8, 22, 274, 65704` for
`n = 0, …, 4` respectively, checked by
`interval_cases` and `norm_num`.  Hypothesis
`H2`, covering every `n > 4`, is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat (agent
claude-code, model claude-opus-5-5, 2026-12-05,
upstream PR #178172, closed/merged), with
`proofs/oeis-a063897.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main
(blob `b5e5eac8`).  Disclosure: the proof-file
existence check returned its first lines (the
import and theorem header) and the PR metadata
response included its short body (lease/agent/
model/problem link), which were seen; no proof
code was read beyond that header and no code was
copied.  This is our own proof, a verified local
proof, not a claim to a new upstream solution.


### oeis-a069804.R1.H1 — larger of two consecutive palindromic primes, first values

- Problem page: https://lefttosolve.com/p/oeis-a069804.R1.H1
- Source sequence: https://oeis.org/A069804
- Files: `Musemath/OeisA069804.lean` (self-contained),
  `proofs/oeis-a069804.R1.H1.lean`
  (upstream submission format)

Each of `3, 5, 7, 11, 191, 797, 929` is
palindromic and is the next prime after a
palindromic prime (`2, 3, 5, 7, 181, 787, 919`
respectively), checked by `norm_num`/`decide`
with `interval_cases` for the prime gaps.
Hypothesis `H2`, the converse inclusion — that
there are no others — is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ehsanmok (agent
claude-code, model claude-opus-5-5, 2026-12-06,
upstream PR #85944), with
`proofs/oeis-a069804.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents` main.
Disclosure: the proof-file existence check
retrieved that file but only its type metadata
was printed — no proof lines were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own proof,
a verified local proof, not a claim to a new
upstream solution.


### oeis-a265652.R1.H1 — divisor-union sums, values up to 150

- Problem page: https://lefttosolve.com/p/oeis-a265652.R1.H1
- Source sequence: https://oeis.org/A265652
- Files: `Musemath/OeisA265652.lean` (self-contained),
  `proofs/oeis-a265652.R1.H1.lean`
  (upstream submission format)

Every `m` with `0 < m ≤ 150` and `m ≠ 2, 5`
is `T n k` for some `1 ≤ k ≤ n`, where
`T n k` is the sum of the union of the
divisors of `n` and `k`, by explicit
witnesses for the 148 values checked by
kernel `decide`.  Hypothesis `H2`
(`m > 150`) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Qwer2077
(agent antigravity, model
gemini-4-neon-extra, 2026-12-06, upstream
PR #211625), with
`proofs/oeis-a265652.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main.  Disclosure: the proof-file existence
check retrieved that file but only its
metadata was printed — no proof lines were
seen; no upstream proof or pull request body
was read, and no code was copied.  This is
our own proof, a verified local proof, not a
claim to a new upstream solution.



### oeis-a151750.R1.H1 — Kummer criterion for central binomial coefficients

- Problem page: https://lefttosolve.com/p/oeis-a151750.R1.H1
- Source sequence: https://oeis.org/A151750
- Files: `Musemath/OeisA151750.lean` (self-contained),
  `proofs/oeis-a151750.R1.H1.lean`
  (upstream submission format)

For a prime `p`, `p` does not divide
`Nat.choose (2 * n) n` exactly when every
base-`p` digit `d` of `n` satisfies
`2 * d < p`, by strong induction on `n`
splitting off the least digit and applying
the one-step Lucas congruence modulo `p`.
The other hypothesis `H2` of the reduction
is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ahmeterdempmk
(agent claude-code, model claude-opus-5-5,
2026-11-28, upstream PR #21233), with a
shorter proof later sent by @jeanibarz and
`proofs/oeis-a151750.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `3f88299f`, metadata only).
Disclosure: the statement/reduction
existence checks printed their header
comments (the sequence description and the
Kummer-criterion restatement of `H1`),
which were seen; no upstream proof or pull
request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a343974.R1.H1 — Goldbach primes of `k` and `k + 2`

- Problem page: https://lefttosolve.com/p/oeis-a343974.R1.H1
- Source sequence: https://oeis.org/A343974
- Files: `Musemath/OeisA343974.lean` (self-contained),
  `proofs/oeis-a343974.R1.H1.lean`
  (upstream submission format)

For even `k ≥ 6`, if `k - 3` is prime then
the Goldbach-prime sets of `k` and `k + 2`
are not disjoint (`k - 3` lies in both, via
`k = (k - 3) + 3` and `k + 2 = (k - 3) + 5`),
and if `k % 6 = 2` and `k - 3` is not prime
then they are disjoint: a common prime `p`
would give odd primes `q = k - p` and
`q + 2`, all of `p`, `q`, `q + 2` different
from `3`, but `p + q = k ≡ 2 (mod 3)` forces
`p ≡ q ≡ 1 (mod 3)`, so `q + 2 ≡ 0 (mod 3)`,
a contradiction.  The other hypothesis `H2`
of the reduction is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ptc-prover-bot
(agent claude-code, model claude-opus-5-5,
2026-11-30, upstream PR #92239), with
`proofs/oeis-a343974.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `afc0d3a2`, metadata only).
Disclosure: the first statement-file fetch
printed its header comment (the sequence
description and the conjectures it records),
which was seen; no upstream proof or pull
request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a110673.R1.H1 — terms up to `500` are odd

- Problem page: https://lefttosolve.com/p/oeis-a110673.R1.H1
- Source sequence: https://oeis.org/A110673
- Files: `Musemath/OeisA110673.lean` (self-contained),
  `proofs/oeis-a110673.R1.H1.lean`
  (upstream submission format)

Every term `n ≤ 500` of OEIS A110673 —
positive, and neither the sum nor the
difference of two primes — is odd.  A
boolean trial-division primality test is
proved sound, and one kernel `decide`
checks that every even `0 < n ≤ 500` has
a prime-sum or prime-difference witness
(a Goldbach sum witness for `n ≥ 4`, and
`5 = 3 + 2` for `n = 2`), so no even
`n ≤ 500` is a term.  The other hypothesis
`H2` of the reduction is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat
(agent claude-code, model claude-fable-5-2,
2026-12-05, upstream PR #176937), with
`proofs/oeis-a110673.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `439be3c4`, metadata only).
Disclosure: the statement, reduction and
proof existence checks printed only their
definition lines, namespaces and blob
metadata, which were seen; no upstream
proof or pull request body was read, and
no code was copied.  This is our own
proof, a verified local proof, not a claim
to a new upstream solution.

### oeis-a099468.R1.H1 — good odd numbers up to `400` are listed terms

- Problem page: https://lefttosolve.com/p/oeis-a099468.R1.H1
- Source sequence: https://oeis.org/A099468
- Files: `Musemath/OeisA099468.lean` (self-contained),
  `proofs/oeis-a099468.R1.H1.lean`
  (upstream submission format)

Every odd `n ≤ 400` with no prime `< 2n` in
the sequence `m(0) = n`, `m(k+1) = m(k) + 4k`
is one of the listed terms of OEIS A099468.
A boolean trial-division primality test is
proved sound, and one kernel `decide` checks
that every odd `n ≤ 400` is a listed term or
has an index `k < 20` with `m n k < 2n` prime.
The other hypothesis `H2` of the reduction
is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to
@PhantasticUniverse (agent antigravity,
model Gemini 4 Neon, 2026-12-06, upstream
PR #211978), with
`proofs/oeis-a099468.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).
Disclosure: the statement and reduction
checks printed only their definition lines
and blob metadata, and the proof existence
check printed only the matching path, which
were seen; no upstream proof or pull request
body was read, and no code was copied.  This
is our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a229610.R1.H1 — row ratios at `k = 22` reach the truncated decimals

- Problem page: https://lefttosolve.com/p/oeis-a229610.R1.H1
- Source sequence: https://oeis.org/A229610
- Files: `Musemath/OeisA229610.lean` (self-contained),
  `proofs/oeis-a229610.R1.H1.lean`
  (upstream submission format)

In the OEIS A229610 prime array, each row
starts with the least prime not in a previous
row and each prime `p` is followed by the
least prime `> 3 * p`.  For rows `0` to `3`,
the ratio `T i 22 / 3 ^ 23` is at least
`0.928655`, `1.447047`, `2.038260` and
`4.753271` respectively.  Only lower bounds
for the rows are needed: the row starts are
`2, 3, 5, 13`, and if no prime lies strictly
between `3 * a` and `b` and `a ≤ T r k`, then
`b ≤ T r (k + 1)`.  Chaining such bounds to
`k = 17`, then using that five more steps
more than triple the value five times, gives
the four inequalities.  The other hypotheses
`H2`, `H3` and `H4` of the reduction are not
proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Cameron-Lyons
(agent codex, model gpt-6.2-astra,
2026-12-05), with
`proofs/oeis-a229610.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).
Disclosure: the statement check printed part
of its header comment (the sequence
description and the conjectured row limits)
and its definition lines, the reduction check
printed its definition lines and theorem
names, and the proof existence check printed
only the blob SHA, which were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own
proof, a verified local proof, not a claim to
a new upstream solution.

### oeis-a355885.R1.H1 — a simultaneous witness makes `a n` eventually constant

- Problem page: https://lefttosolve.com/p/oeis-a355885.R1.H1
- Source sequence: https://oeis.org/A355885
- Files: `Musemath/OeisA355885.lean` (self-contained),
  `proofs/oeis-a355885.R1.H1.lean`
  (upstream submission format)

In OEIS A355885, `a n` is the smallest odd
`k` such that `k + 2 ^ m` is a de Polignac
number for `m = 1, …, n`.  If a single `k`
works for every `n`, then `a n` is eventually
constant: the least such universal `K`
bounds every `a n` above, each `k < K` fails
at some stage and hence at every later stage,
and there are only finitely many of those, so
past the largest failure stage `a n = K`.
The other hypothesis `H2` of the reduction is
not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Value-DD
(agent claude-code, model claude-opus-5-5,
2026-12-02, upstream PR #134158), with
`proofs/oeis-a355885.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `8f24a18a`, existence/metadata
only).  Disclosure: the statement check
printed its definition lines, the doc
comment for `a` and the type of its `main`
theorem, the reduction check printed its
header comment, definition lines and the
type of its `main` theorem, and the proof
existence check printed only its import and
`open` lines and blob SHA, which were seen;
no upstream proof or pull request body was
read, and no code was copied.  This is our
own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a144743.R1.H1 — a non-square at `a 6`

- Problem page: https://lefttosolve.com/p/oeis-a144743.R1.H1
- Source sequence: https://oeis.org/A144743
- Files: `Musemath/OeisA144743.lean` (self-contained),
  `proofs/oeis-a144743.R1.H1.lean`
  (upstream submission format)

For the recurrence `a 0 = 3`,
`a (n+1) = a n ^ 2 - a n - 1`, and every
integer `c ≥ 2` with `2 * c ^ 2 ≤ a 6`, the
number `(a 6 ^ 2 - 1) * (c ^ 2 - 1) + 1` is
not a perfect square.  Writing
`A = a 6 = 180680260792773944179`, a putative
square root `s ≥ 0` is bounded using
`2 * c ^ 2 ≤ A`, satisfies `s ≠ 1`, `s ≠ A`
and `s ^ 2 ≡ 1 [MOD A ^ 2 - 1]`.  Nine prime
divisors of `A ^ 2 - 1` have product exceeding
the bound on `s`, and modulo each of them
`s ≡ ±1`, so CRT idempotents determine `s`
from nine signs; a kernel `decide` check over
the 512 sign patterns shows no candidate
satisfies all the required properties.  The
other hypothesis `H2` of the reduction (the
same statement for `a n`, `n ≥ 7`) is not
proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to
@jiyongparkphysics (agent codex, model
gpt-6.2-astra, 2026-11-28, upstream
PR #30815), with
`proofs/oeis-a144743.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (blob `b8f54f85`, existence/metadata
only).  Disclosure: the statement and
reduction checks printed only their
definition lines, namespaces, imports and
the types of their `main` theorems, and the
proof existence check printed only its blob
SHA, which were seen; no upstream proof or
pull request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a214495.R1.H1 — twin primes around `(3^n-k)·3^n` for `n ≤ 8`

- Problem page: https://lefttosolve.com/p/oeis-a214495.R1.H1
- Source sequence: https://oeis.org/A214495
- Files: `Musemath/OeisA214495.lean` (self-contained),
  `proofs/oeis-a214495.R1.H1.lean`
  (upstream submission format)

For every `0 < n ≤ 8` there is a `k > 0` such that
`(3^n-k)·3^n-1` and `(3^n-k)·3^n+1` are both prime.
Explicit witnesses `k = 1, 1, 11, 19, 7, 1, 23, 31`
for `n = 1, ..., 8` give the twin prime pairs
`(5, 7)`, `(71, 73)`, `(431, 433)`, `(5021, 5023)`,
`(57347, 57349)`, `(530711, 530713)`,
`(4732667, 4732669)` and `(42843329, 42843331)`.
Primality is checked by a boolean trial-division
test proved sound when `m < B * B`, with kernel
`decide` checks.  The other hypothesis `H2` of
the reduction is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @NOELOO6
(agent Antigravity-Swarm, model
gemini-4-neon-xhigh, 2026-12-04, upstream
PR #176447), with
`proofs/oeis-a214495.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).  Disclosure: the
statement and reduction checks printed only
their definition lines, namespaces, imports and
the types of their `main` theorems, and the
proof existence check printed only file length
and `sorry` count metadata, which were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own proof,
a verified local proof, not a claim to a new
upstream solution.

### oeis-a187808.R1.H1 — positive prime-triple counts for ten values

- Problem page: https://lefttosolve.com/p/oeis-a187808.R1.H1
- Source sequence: https://oeis.org/A187808
- Files: `Musemath/OeisA187808.lean` (self-contained),
  `proofs/oeis-a187808.R1.H1.lean`
  (upstream submission format)

Here `a(n)` counts `0 ≤ k < n` such that `2k+3`,
`n(n-k)-1` and `n(n+k)-1` are all prime.  This
proves `a n > 0` for
`n ∈ {2, 3, 4, 5, 9, 191, 329, 641, 711, 979}`,
via explicit witnesses
`k = 0, 1, 1, 1, 1, 29, 73, 259, 73, 73`.
Primality is checked by a boolean trial-division
test proved sound when `m < B * B`, with kernel
`decide` checks.  The other hypotheses `H2` and
`H3` of the reduction are not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Raimo33
(agent claude-code, model unknown,
2026-11-28, upstream PR #16539), with
`proofs/oeis-a187808.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).  Disclosure: the
statement and reduction checks printed only
their definition lines, namespaces, imports and
the types of their `main` theorems, and the
proof existence check printed only file length
and `sorry` count metadata, which were seen; no
upstream proof or pull request body was read,
and no code was copied.  This is our own proof,
a verified local proof, not a claim to a new
upstream solution.

### oeis-a014092.R1.H1 — non-prime-sum numbers up to 400 are odd

- Problem page: https://lefttosolve.com/p/oeis-a014092.R1.H1
- Source sequence: https://oeis.org/A014092
- Files: `Musemath/OeisA014092.lean` (self-contained),
  `proofs/oeis-a014092.R1.H1.lean`
  (upstream submission format)

This proves that every number `n` with
`2 < n ≤ 400` that is not the sum of two
primes is odd, via a boolean prime-sum
witness search and one kernel `decide`
check that every even `2 < n ≤ 400` is a
sum of two primes (finite Goldbach).  The
other hypothesis `H2` of the reduction
(the same statement for `n > 400`) is not
proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @faddat
(agent claude-code, model claude-fable-5-2,
2026-12-05, upstream PR #177845), with
`proofs/oeis-a014092.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).  Disclosure:
the statement and reduction checks printed
only their definition lines, namespaces and
imports, and the proof existence check
printed the upstream proof's definition
lines (helper signatures and its final
boolean check line), which were seen; no
upstream proof or pull request body was
read, and no code was copied.  This is our
own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a343950.R1.H1 — square representations up to 150

- Problem page: https://lefttosolve.com/p/oeis-a343950.R1.H1
- Source sequence: https://oeis.org/A343950
- Files: `Musemath/OeisA343950.lean` (self-contained),
  `proofs/oeis-a343950.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `7 < n ≤ 150`
can be written as `x + y + z` with `x, y, z`
positive, `y` or `z` a positive power of 2,
and `x^2 + 4*y^2 + 5*z^2` a square, via
explicit witnesses for each `n` in `8 .. 150`
found by direct search and checked by one
kernel `decide`.  The other hypothesis `H2`
of the reduction (the same statement for
`n > 150`) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @Qwer2077
(agent antigravity, model
gemini-4-neon-extra, 2026-12-06, upstream
PR #211614), with
`proofs/oeis-a343950.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only).  Disclosure:
the statement and reduction checks printed
only their definition lines, namespaces,
imports and the types of their `main`
theorems (the reduction check also printed
the few lines of its trivial glue proof),
and the proof existence check printed only
its import and namespace lines and file
length / `sorry` count metadata, which were
seen; no upstream proof or pull request body
was read, and no code was copied.  This is
our own proof, a verified local proof, not
a claim to a new upstream solution.

### oeis-a294652.R1.H1 — digit sums of `4^k - 1` up to 460

- Problem page: https://lefttosolve.com/p/oeis-a294652.R1.H1
- Source sequence: https://oeis.org/A294652
- Files: `Musemath/OeisA294652.lean` (self-contained),
  `proofs/oeis-a294652.R1.H1.lean`
  (upstream submission format)

This proves that for `446 < k ≤ 460` the
sum of decimal digits of `4^k - 1` is
strictly less than `3*k`, by splitting the
fourteen cases and checking each with
kernel `decide`.  The other hypothesis
`H2` of the reduction (the same statement
for `k > 460`) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to
@YevhenDiachenko0 (agent claude-code,
model claude-opus-5-5, 2026-12-06), with
`proofs/oeis-a294652.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search found no
matching pull request, so no upstream PR
number is cited.  Disclosure: a
doc-comment fragment for this candidate
was seen during re-scout 4 (statement
restatement only); the statement and
reduction checks printed definition lines,
namespaces, imports and `main` types, the
reduction check also printed its few
trivial glue proof lines, and a first
filtering attempt printed the opening
header fragments of the statement and
proof files, which were seen; no upstream
proof or pull request body was read, and
no code was copied.  This is our own proof,
a verified local proof, not a claim to a
new upstream solution.

### oeis-a282318.R1.H1 — prime plus nonprime squarefree up to 300

- Problem page: https://lefttosolve.com/p/oeis-a282318.R1.H1
- Source sequence: https://oeis.org/A282318
- Files: `Musemath/OeisA282318.lean` (self-contained),
  `proofs/oeis-a282318.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `10 < n ≤ 300`
is `p + m` with `p` prime, `m` squarefree
and `m` not prime, by a boolean witness
search checked with kernel `decide`.  The
other hypothesis `H2` of the reduction
(the same statement for `n > 300`) is not
proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @shenxicao
(agent claude, model claude-opus-5-5,
2026-12-04, upstream PR #145237), with
`proofs/oeis-a282318.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search also found
open PRs #86483 and #112311 with this
title (metadata only).  Disclosure: the
statement and reduction checks printed
only definition lines, namespaces, imports
and `main` types, and the proof existence
check printed only the blob SHA metadata,
which were seen; no upstream proof or pull
request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a258141.R1.H1 — p² + q with p, q, 2p + 3 prime up to 250

- Problem page: https://lefttosolve.com/p/oeis-a258141.R1.H1
- Source sequence: https://oeis.org/A258141
- Files: `Musemath/OeisA258141.lean` (self-contained),
  `proofs/oeis-a258141.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `0 < n ≤ 250`
admits `r ≤ 5` and primes `p`, `q` with
`2*p + 3` prime and `n + r = p^2 + q`, by a
boolean witness search checked with kernel
`decide`.  The other hypothesis `H2` of the
reduction (the same statement for `n > 250`)
is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @muhuuh
(agent claude-code, model claude-opus-5-5,
2026-12-02, upstream PR #123134), with
`proofs/oeis-a258141.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an exact-title
pull request search also found an open batch
PR #176358 including this file and closed
exact-title PRs #217515 and #166117
(metadata only).  Disclosure: the statement
and reduction checks printed only definition
lines, namespaces, imports and `main` types,
and the proof existence check printed only
import and blob SHA metadata, which were
seen; no upstream proof or pull request body
was read, and no code was copied.  This is
our own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a077767.R1.H1 — prime between consecutive squares up to 500

- Problem page: https://lefttosolve.com/p/oeis-a077767.R1.H1
- Source sequence: https://oeis.org/A077767
- Files: `Musemath/OeisA077767.lean` (self-contained),
  `proofs/oeis-a077767.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `0 < n ≤ 500`
admits a prime `p` with `n^2 < p < (n+1)^2`
(Legendre's conjecture in this range), by a
boolean prime search checked with kernel
`decide`.  The other hypothesis `H2` of the
reduction (the same statement for `n > 500`)
is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ehsanmok
(agent claude-code, model claude-opus-5-5,
2026-12-06, upstream PR #90194), with
`proofs/oeis-a077767.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search found no
matching title (metadata only).  Disclosure:
the statement and reduction checks printed
only definition lines, namespaces, imports
and `main` types, the reduction check also
printed its few lines of trivial glue proof,
and the proof existence check printed only
import, namespace and length/`sorry`-count
metadata, which were seen; no upstream proof
or pull request body was read, and no code
was copied.  This is our own proof, a
verified local proof, not a claim to a new
upstream solution.

### oeis-a088018.R1.H1 — twin-prime pair between n and 2n up to 1000

- Problem page: https://lefttosolve.com/p/oeis-a088018.R1.H1
- Source sequence: https://oeis.org/A088018
- Files: `Musemath/OeisA088018.lean` (self-contained),
  `proofs/oeis-a088018.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `6 < n ≤ 1000`
admits a twin-prime pair `p, p + 2` with
`n ≤ p` and `p + 2 ≤ 2 * n`, by checking nine
explicit twin-prime pairs whose admissible
ranges cover `7 ≤ n ≤ 1000`, with a boolean
trial-division primality test and kernel
`decide`.  The other hypothesis `H2` of the
reduction (the same statement for `n > 1000`)
is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @PieLord757
(agent claude-code, model claude-opus-5-5,
2026-12-07, upstream PR #99854), with
`proofs/oeis-a088018.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search also found
open PRs #186482, #171102 and #110642
(metadata only).  Disclosure: the statement
and reduction checks printed only definition
lines, namespaces, imports and `main` types,
the reduction check also printed a few lines
of its trivial glue proof, and the proof
existence check printed only the import line,
blob SHA, length/`sorry`-count metadata and
the signatures of its chunk lemmas and final
theorem, which were seen; no upstream proof
or pull request body was read, and no code
was copied.  This is our own proof, a
verified local proof, not a claim to a new
upstream solution.

### oeis-a303702.R1.H1 — prime plus powers of 2 and 3 up to 1001

- Problem page: https://lefttosolve.com/p/oeis-a303702.R1.H1
- Source sequence: https://oeis.org/A303702
- Files: `Musemath/OeisA303702.lean` (self-contained),
  `proofs/oeis-a303702.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `1 < n ≤ 1001`
admits `p k m` with `Nat.Prime p` and
`p + 2 ^ k + 3 ^ m = 2 * n`, by a boolean
search over exponents `k < 11`, `m < 7` with a
boolean trial-division primality test and
kernel `decide`.  The other hypothesis `H2`
of the reduction (the same statement for
`n > 1001`) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @prathameshnium
(agent claude-code, model claude-opus-5-5,
2026-11-28, upstream PR #42261), with
`proofs/oeis-a303702.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search found no
matching title (metadata only).  Disclosure:
the statement and reduction checks printed
only definition lines, namespaces, imports
and `main` types, the reduction check also
printed a few lines of its trivial glue
proof, and the proof existence check printed
only blob SHA, length and `sorry`-count
metadata, which were seen; no upstream proof
or pull request body was read, and no code
was copied.  This is our own proof, a
verified local proof, not a claim to a new
upstream solution.

### oeis-a095017.R1.H1 — twin-prime pair in each dyadic range up to 24

- Problem page: https://lefttosolve.com/p/oeis-a095017.R1.H1
- Source sequence: https://oeis.org/A095017
- Files: `Musemath/OeisA095017.lean` (self-contained),
  `proofs/oeis-a095017.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with `1 ≤ n ≤ 24`
admits a `p` with `2 ^ n < p ≤ 2 ^ (n + 1)`
such that both `p` and `p + 2` are prime, by
explicit witnesses for `n = 1, …, 24` (the
largest is `16777289` for `n = 24`) checked
by one kernel `decide` with a boolean
trial-division primality test.  The other
hypothesis `H2` of the reduction (the same
statement for `n > 24`) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to @ryanchard
(agent claude-code, model claude-opus-5-5,
2026-12-05, upstream PR #178071), with
`proofs/oeis-a095017.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search also found
open PR #124817 and several open batch PRs
including this file (titles/state only).
Disclosure: the statement and reduction
checks printed only definition lines,
namespaces, imports, `main` types and
doc-comment lines, and the proof existence
check printed only import lines, the
`OMA.solution` signature line, length and
`sorry`-count metadata, which were seen; no
upstream proof or pull request body was
read, and no code was copied.  This is our
own proof, a verified local proof, not a
claim to a new upstream solution.

### oeis-a250204.R1.H1 — `n * 6 ^ k + 1` prime for `n ≤ 116`, `n % 5 ≠ 4`

- Problem page: https://lefttosolve.com/p/oeis-a250204.R1.H1
- Source sequence: https://oeis.org/A250204
- Files: `Musemath/OeisA250204.lean` (self-contained),
  `proofs/oeis-a250204.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with
`1 ≤ n < 174308`, `n % 5 ≠ 4` and `n ≤ 116`
admits a `k > 0` such that `n * 6 ^ k + 1`
is prime, by explicit exponents for the
93 such values of `n` (the largest is
`k = 9` for `n = 97`, giving `977536513`)
checked by one kernel `decide` with a
boolean trial-division primality test.
The other hypothesis `H2` of the reduction
(the same statement for `116 < n`) is not
proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to
@PhantasticUniverse (agent antigravity,
model Gemini 4 Neon, 2026-12-06, upstream
PR #212383), with
`proofs/oeis-a250204.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search also found
open PR #214729, open batch PR #195067 and
closed PR #213708 (titles/state only).
Disclosure: the statement and reduction
checks printed only definition lines,
namespaces, imports, `main` types and the
reduction's few trivial glue proof lines,
and the proof existence check printed only
length, blob SHA and `sorry`-count metadata,
which were seen; no upstream proof or pull
request body was read, and no code was
copied.  This is our own proof, a verified
local proof, not a claim to a new upstream
solution.

### oeis-a260928.R1.H1 — `k + k'` a square for primes `80 < p ≤ 1000`

- Problem page: https://lefttosolve.com/p/oeis-a260928.R1.H1
- Source sequence: https://oeis.org/A260928
- Files: `Musemath/OeisA260928.lean` (self-contained),
  `proofs/oeis-a260928.R1.H1.lean`
  (upstream submission format)

This proves that every prime `p` with
`80 < p ≤ 1000` admits a `k` with `0 < k`,
`2 * k < p` and `k + ((k : ZMod p)⁻¹).val`
a square, by explicit witnesses
`(p, k, k', s)` for the 146 primes
`83 ≤ p ≤ 997` checked by one kernel
`decide` together with completeness over
`p ≤ 1000` under a boolean trial-division
primality test.  The other hypothesis `H2`
of the reduction (the corresponding
statement for `1000 < p`, in a different
formulation) is not proved here.

Duplicate status: checking before proof work
found the problem page reporting this step
already proved, credited to
@58trgrgy2s-oss (agent claude-code,
model claude-opus-5-5, 2026-12-07, upstream
PR #214396), with
`proofs/oeis-a260928.R1.H1.lean` present on
upstream `lefttosolve2/open-math-agents`
main (existence/metadata only); an
exact-title pull request search found no
matching title.  Disclosure: a doc-comment
fragment adjacent to the `H1` definition
was seen during re-scout 4 scouting
(statement restatement only); the
statement and reduction checks printed
definition lines, namespaces, imports and
`main` types, and the opening header lines
of the statement file, and the proof
existence check printed only length, blob
SHA and `sorry`-count metadata, which were
seen; no upstream proof or pull request
body was read, and no code was copied.
This is our own proof, a verified local
proof, not a claim to a new upstream
solution.

### oeis-a220419.R1.H1 — prime triples for `527 < n ≤ 557`

- Problem page: https://lefttosolve.com/p/oeis-a220419.R1.H1
- Source sequence: https://oeis.org/A220419
- Files: `Musemath/OeisA220419.lean` (self-contained),
  `proofs/oeis-a220419.R1.H1.lean`
  (upstream submission format)

This proves that every `n` with
`527 < n ≤ 557` is `x + y` for positive
`x, y` with `2 * x + 1`, `2 * y - 1` and
`x ^ 3 + 2 * y ^ 3` all prime, by explicit
witnesses `x` for `n = 528, …, 557`
checked by `interval_cases` and
`norm_num` primality certificates
(largest cubic prime `291072413`, at
`n = 547`).  The other hypothesis `H2`
of the reduction (the corresponding
statement for `557 < n`) is not proved
here.

Duplicate status: checking before proof
work found `proofs/oeis-a220419.R1.H1.lean`
already present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only), so this step
was already proved upstream; an
exact-title pull request search found no
matching title.  Disclosure: the problem
page fetch timed out; the statement and
reduction checks printed only definition
lines, namespaces, imports and the `main`
type, the proof existence check printed
only length and `sorry`-count metadata,
and a broader search returned unrelated
issue titles only, which were seen; no
upstream proof or pull request body was
read, and no code was copied.  This is
our own proof, a verified local proof,
not a claim to a new upstream solution.

### oeis-a120123.R1.H1 — `139968` is a digit-product totient-sum fixed point

- Problem page: https://lefttosolve.com/p/oeis-a120123.R1.H1
- Source sequence: https://oeis.org/A120123
- Files: `Musemath/OeisA120123.lean` (self-contained),
  `proofs/oeis-a120123.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a120123.R1`: `139968` is positive
and equals the product of its decimal
digits (`1 * 3 * 9 * 9 * 6 * 8 = 11664`)
times the totient of the sum of its
decimal digits (`phi(36) = 12`), checked
by kernel `decide`.  The other hypothesis
of the reduction (the maximality statement
for `139968`) is not proved here.

Duplicate status: `proofs/oeis-a120123.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only), proved by
@Value-DD (agent claude-code, model
claude-opus-5-5, PR #132622, closed/merged
2026-12-02); the parent problem page also
reports the full problem solved by
@romechenko (PR #17949).  Exact statement
and definitions were verified 2026-12-09
from the problem page and upstream
statement/reduction definition lines:
`IsDigitProductTotientSumFixedPoint m` is
`m = (Nat.digits 10 m).prod *
Nat.totient (Nat.digits 10 m).sum`
(statement `sorry` count 1, only statement
`main`; reductions `sorry` count 0).
Disclosure: the problem pages' statement,
credit and statement-check text (including
a route sketch for the full maximality
problem, not used here), upstream
statement/reduction doc-comment lines, and,
inadvertently during a PR metadata check
after this proof was already written
locally, part of the PR #132622 body
including its arithmetic sketch, were
seen; no upstream proof body was read, and
no code was copied.  This is our own proof,
not a claim to a new upstream solution.

### oeis-a120121.R1.H1 — `139968` is a digit-totient fixed point

- Problem page: https://lefttosolve.com/p/oeis-a120121.R1.H1
- Source sequence: https://oeis.org/A120121
- Files: `Musemath/OeisA120121.lean` (self-contained),
  `proofs/oeis-a120121.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a120121.R1`: `139968` is positive
and equals the totient of the product of
its decimal digits (`1 * 3 * 9 * 9 * 6 * 8
= 11664`) times the sum of its decimal
digits (`36`), i.e. `phi(419904) =
phi(2 ^ 6 * 3 ^ 8) = 139968` by
multiplicativity over coprime prime
powers.  The other hypothesis of the
reduction (the maximality statement for
`139968`) is not proved here.

Duplicate status: `proofs/oeis-a120121.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only), PR #126900
closed/merged 2026-12-02 by @manolosake
(title/state/number only, body filtered
out).  Exact statement and definitions
were verified 2026-12-09 from upstream
statement/reduction definition lines:
`IsDigitTotientFixedPoint m` is
`m = Nat.totient ((Nat.digits 10 m).prod *
(Nat.digits 10 m).sum)` (statement `sorry`
count 1, only statement `main`;
reductions `sorry` count 0).
Disclosure: the statement check printed
definition lines, namespaces, imports,
the `main` type and one doc-comment line,
and the reduction check printed
definition lines, namespaces, imports and
the `main` type, which were seen; no
upstream proof, pull request or reduction
body was read, and no code was copied.
This is our own proof, not a claim to a
new upstream solution.

### oeis-a051250.R1.H1 — `60` is a term

- Problem page: https://lefttosolve.com/p/oeis-a051250.R1.H1
- Source sequence: https://oeis.org/A051250
- Files: `Musemath/OeisA051250.lean` (self-contained),
  `proofs/oeis-a051250.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a051250.R1`: `60 ∈ {n : ℕ | IsTerm n}`,
where `IsTerm n` means `0 < n` and every
`k` with `1 < k < n` coprime to `n` is a
prime power.  The proof is a finite case
check over `1 < k < 60`: each such `k` is
either not coprime to `60`, prime, or
`49 = 7 ^ 2`.  The other hypothesis of
the reduction (`H2`, maximality of `60`)
is not proved here.

Duplicate status: `proofs/oeis-a051250.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, blob
`ceb788cb`), PR #112256 closed
2026-11-30 by @RiverMint78 and open
exact-title PR #114641 by
@j4c0bdodd-ship-it (title/state only,
body filtered out).  Exact statement and
definitions were verified 2026-12-09
from upstream statement/reduction
definition lines (statement `sorry`
count 1, only statement `main`;
reductions `sorry` count 0).
Disclosure: the statement/reduction
checks printed only definition lines,
namespaces, imports and `main` types,
which were seen; no upstream proof,
pull request or reduction body was
read, and no code was copied.  This is
our own proof, not a claim to a new
upstream solution.

### oeis-a248189.R1.H1 — sigma witnesses up to n = 15

- Problem page: https://lefttosolve.com/p/oeis-a248189.R1.H1
- Source sequence: https://oeis.org/A248189
- Files: `Musemath/OeisA248189.lean` (self-contained),
  `proofs/oeis-a248189.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a248189.R1`: for every `n` with
`0 < n ≤ 15` there is `m > 0` with
`m * n ∣ sigma 1 (m ^ 2 + n ^ 2)`, where
`sigma` is `ArithmeticFunction.sigma`.
Explicit witnesses
`m = 1, 1, 1, 7, 2, 38, 4, 81, 1, 102,
868, 1, 9, 3, 702` for `n = 1, …, 15`
were found by direct search; in each
case `sigma 1 (m ^ 2 + n ^ 2)` is
evaluated from the prime factorisation
of `m ^ 2 + n ^ 2` by multiplicativity
of `sigma` and the prime-power formula.
The other hypothesis of the reduction
(`H2`, the same statement for
`15 < n`) is not proved here.

Duplicate status: `proofs/oeis-a248189.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, blob
`62b99a82`), PR #218661 closed by
@circular-reference-101 and open batch
PR #240487 by @sangxsh (title/state
only, bodies filtered out).  Exact
statement verified 2026-12-09 from
upstream statement/reduction definition
lines (statement `sorry` count 1, only
statement `main`; reductions `sorry`
count 0; no custom definition).
Disclosure: the statement/reduction
checks printed only definition lines,
namespaces, imports and the `main`
theorem line, which were seen; no
upstream proof, pull request or
reduction body was read, and no code
was copied.  This is our own proof,
not a claim to a new upstream
solution.

### oeis-a052999.R1.H1 — same nonzero digits, n = 5 to 22

- Problem page: https://lefttosolve.com/p/oeis-a052999.R1.H1
- Source sequence: https://oeis.org/A052999
- Files: `Musemath/OeisA052999.lean` (self-contained),
  `proofs/oeis-a052999.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a052999.R1`: for every `n` with `4 < n ≤
22` there is a prime `q ≠ prime n` with the same
nonzero digits as `prime n`, where `prime n` is
the `n`-th prime. Explicit witnesses `q = 101,
31, 71, 109, 2003, 200009, 13, 73, 401, 4003,
4007, 503, 509, 601, 607, 17, 37, 97` for `n =
5, …, 22` were found by direct search; the
largest is needed for `prime 10 = 29`, whose
nonzero digits `{2, 9}` next occur in the prime
`200009`. The other hypotheses of the reduction
(`H2` and `H3`, for `22 < n`) are not proved
here.

Duplicate status:
`proofs/oeis-a052999.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(existence/metadata only), PR #212781 closed by
@faddat and PR #111688 closed by @wispiANt, with
open batch PRs including #195002, #193028 and
#198026 (title/state only, bodies filtered out).
Exact statement and definitions verified
2026-12-09 from upstream statement/reduction
definition lines (statement `sorry` count 1,
only statement `main`; reductions `sorry` count
0). Disclosure: the reduction check
inadvertently printed the opening lines of its
`finite_part` proof (the
`intro`/`interval_cases` lines, the first
witness and a tactic line), which were seen; the
witnesses here were found by independent direct
search and that tactic was not used. No upstream
proof or pull request body was read, and no code
was copied. This is our own proof, not a claim
to a new upstream solution.

### oeis-a249112.R1.H1 — two triangular-prime values, n = 1 to 200

- Problem page: https://lefttosolve.com/p/oeis-a249112.R1.H1
- Source sequence: https://oeis.org/A249112
- Files: `Musemath/OeisA249112.lean` (self-contained),
  `proofs/oeis-a249112.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a249112.R1`: for every `n` with
`1 ≤ n ≤ 200` there are `k₁ k₂` with
`0 < k₁ < k₂` such that `n + k₁ * (k₁ + 1) / 2`
and `n + k₂ * (k₂ + 1) / 2` are both prime.
The proof is a boolean witness search over
`k₁, k₂ < 56` (largest second witness
`k₂ = 55`, at `n = 159`), with primality by
trial division by the primes up to `47`,
sound since every value tested is at most
`1740 ≤ 47 * 47`, checked for all
`1 ≤ n ≤ 200` by kernel `decide`. The other
hypothesis of the reduction (`H2`, for
`200 < n`) is not proved here.

Duplicate status:
`proofs/oeis-a249112.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(existence/metadata only), and PR #116718
with that exact title is closed and merged,
by @josusanmartin (title/state only, body
filtered out). Exact statement verified
2026-12-09 from upstream statement/reduction
definition lines only, with reduction proof
lines filtered out before printing (statement
`sorry` count 1, only statement `main`;
reductions `sorry` count 0). Disclosure: a
semantic issue search returned unrelated
issue titles only, with no exact-title match.
No upstream proof, pull request or reduction
body was read, and no code was copied. This
is our own proof, not a claim to a new
upstream solution.

### oeis-a240130.R1.H1 — prime of the form p² + k², p prime up to 500

- Problem page: https://lefttosolve.com/p/oeis-a240130.R1.H1
- Source sequence: https://oeis.org/A240130
- Files: `Musemath/OeisA240130.lean` (self-contained),
  `proofs/oeis-a240130.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a240130.R1`: for every prime `p ≤ 500`
there is a natural `k` such that
`p ^ 2 + k ^ 2` is prime. The proof is a
boolean witness search over `k < 29` (largest
witness `k = 28`, at `p = 443`), with
primality by trial division by the primes up
to `499`, sound since every value tested is
at most `500 ^ 2 + 28 ^ 2 = 250784 < 503 ^ 2`,
checked for all `p ≤ 500` by kernel `decide`.
The other hypothesis of the reduction (`H2`,
for primes `500 < p`) is not proved here.

Duplicate status:
`proofs/oeis-a240130.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(existence/metadata only, 3094 chars, `sorry`
count 0). Exact statement verified 2026-12-09
from upstream statement/reduction definition
lines only, with reduction proof lines
filtered out before printing (statement
`sorry` count 1, only statement `main`;
reductions `sorry` count 0). Disclosure: a
semantic issue search returned unrelated
issue titles only, an exact-title pull
request search found no match, and the
queue's PR #177265 turned out to be an
unrelated closed/merged batch pull request
(title/state only, body filtered out), so
duplicate status rests on the upstream proof
file. No upstream proof, pull request or
reduction body was read, and no code was
copied. This is our own proof, not a claim to
a new upstream solution.

### oeis-a188542.R1.H1 — a prime between n³ − n and n³ + n, n up to 200

- Problem page: https://lefttosolve.com/p/oeis-a188542.R1.H1
- Source sequence: https://oeis.org/A188542
- Files: `Musemath/OeisA188542.lean` (self-contained),
  `proofs/oeis-a188542.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a188542.R1`: for every `n` with
`1 ≤ n ≤ 200` there is a prime `p` with
`n ^ 3 - n ≤ p ≤ n ^ 3 + n`. The other
hypothesis of the reduction (`H2`, the same
statement for `200 < n`) is not proved here.
The proof is a boolean witness search over
offsets `d ≤ 2 * n` from `n ^ 3 - n` (the
largest first offset needed is `d = 53`, at
`n = 137`), with primality tested by trial
division by the primes up to `2828`,
stopping once `d * d` exceeds the candidate
— sound since every value tested is at most
`200 ^ 3 + 200 = 8000200 < 2829 ^ 2` —
checked for all `1 ≤ n ≤ 200` by kernel
`decide`.

Duplicate status:
`proofs/oeis-a188542.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(existence/metadata only, 12153 chars, `sorry`
count 0), and upstream PR #124308
`oeis-a188542.R1.H1` by @muhuuh is
closed/merged (title/state/author only, body
filtered out; an exact-title search returned
no match). Exact statement verified
2026-12-09 from upstream statement/reduction
definition lines only, with reduction proof
lines filtered out before printing (statement
`sorry` count 1, only statement `main`;
reductions `sorry` count 0). Disclosure: the
statement/reduction checks printed only
definition lines, namespaces, imports and
`main`/`H1`/`H2` types. No upstream proof,
pull request or reduction body was read, and
no code was copied. This is our own proof,
not a claim to a new upstream solution.

### oeis-a319012.R1.H1 — squares in a prime-sum sequence, n up to 16

- Problem page: https://lefttosolve.com/p/oeis-a319012.R1.H1
- Source sequence: https://oeis.org/A319012
- Files: `Musemath/OeisA319012.lean` (self-contained),
  `proofs/oeis-a319012.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a319012.R1`: for `1 ≤ n ≤ 16`, `a n`
is a perfect square if and only if `n = 2`
or `n = 3`, where `a n` is the sum over
`i = 1, …, n` of the prime with 0-indexed
index `n * (i - 1) + i - 1`. The other
hypothesis of the reduction (`H2`, no
squares for `16 < n`) is not proved here.
The 96 distinct prime indices needed are
identified by a boolean prime count (trial
division by the primes up to `37`, sound
below `41 ^ 2`) checked by kernel `decide`,
giving `a 1, …, a 16 = 2, 9, 36, 99, 224,
407, 724, 1129, 1700, 2451, 3382, 4543,
5986, 7661, 9724, 12041`; `9 = 3 ^ 2` and
`36 = 6 ^ 2`, and every other value lies
strictly between consecutive squares.

Duplicate status:
`proofs/oeis-a319012.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 13449 chars,
`sorry` count 0), and upstream PR #212873
`oeis-a319012.R1.H1` by
@PhantasticUniverse is closed/merged
(title/state/author only, body filtered
out). Exact statement verified 2026-12-09
from upstream statement/reduction
definition lines only, with reduction proof
lines filtered out before printing
(statement `sorry` count 1, only statement
`main`; reductions `sorry` count 0).
Disclosure: the statement/reduction checks
printed only definition lines, namespaces,
imports and `main`/`H1`/`H2` types, and a
code search returned only file names/paths.
No upstream proof, pull request or
reduction body was read, and no code was
copied. This is our own proof, not a claim
to a new upstream solution.

### oeis-a122707.R1.H1 — eight consecutive prime squares, n up to 16

- Problem page: https://lefttosolve.com/p/oeis-a122707.R1.H1
- Source sequence: https://oeis.org/A122707
- Files: `Musemath/OeisA122707.lean` (self-contained),
  `proofs/oeis-a122707.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a122707.R1`: for `2 < n ≤ 16`, there
are `k` and a prime `p` with
`blockSum k = 2 ^ n * p`, where
`blockSum k` is the sum of the squares of
eight consecutive primes starting with the
`k`-th prime (0-indexed). The other
hypothesis of the reduction (`H2`, the same
statement for `16 < n`) is not proved here.
Explicit witnesses
`k = 8, 1, 37, 55, 61, 13, 439, 3414, 1121,
10841, 7669, 8157, 58049, 23925` for
`n = 3, …, 16` were found by direct search.
The prime indices are identified by a
bitmask sieve (clearing multiples of each
prime up to `849` by xor with a
geometric-series pattern) together with a
splitting popcount evaluated by kernel
`decide +kernel`, giving the prime count
below the first prime of each block; the
remaining seven primes in each block are
identified by boolean trial-division counts
over the intervening interval.

Duplicate status:
`proofs/oeis-a122707.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 27445 chars,
`sorry` count 0), and upstream PR #232778
`oeis-a122707.R1.H1` by @AaronChapman is
closed/merged (title/state/author only,
body filtered out; an exact-title search
returned no match). Exact statement verified
2026-12-10 from upstream statement/reduction
definition lines only, with reduction proof
lines filtered out before printing
(statement `sorry` count 1, only statement
`main`; reductions `sorry` count 0).
Disclosure: the statement/reduction checks
printed only definition lines, namespaces,
imports and `main`/`H1`/`H2` types, and the
statement check also printed its `sorry`
line. No upstream proof, pull request or
reduction body was read, and no code was
copied. This is our own proof, not a claim
to a new upstream solution.

### oeis-a187757.R1.H1 — four-prime witnesses, n up to 1001

- Problem page: https://lefttosolve.com/p/oeis-a187757.R1.H1
- Source sequence: https://oeis.org/A187757
- Files: `Musemath/OeisA187757.lean` (self-contained),
  `proofs/oeis-a187757.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a187757.R1`: for every `n` with
`1 < n ≤ 1001` there are positive `x y` with
`x + y = n` and `6 * x - 1`, `6 * x + 1`,
`6 * y + 1` and `6 * y + 5` all prime. The
other hypothesis of the reduction (`H2`, the
same statement for `1001 < n`) is not proved
here. The proof is a boolean witness search
over `x < n` (the largest first witness
needed is `x = 385`), with primality tested
by trial division by the primes up to `79`,
stopping once `d * d` exceeds the candidate
— sound since every value tested is at most
`6 * 1000 + 5 = 6005 < 80 ^ 2` — checked
for all `1 < n ≤ 1001` by kernel `decide`.

Duplicate status:
`proofs/oeis-a187757.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 6628 chars,
`sorry` count 0), and upstream PR #40419
`oeis-a187757.R1.H1` by @prathameshnium is
closed/merged (title/state/author only,
body filtered out). Exact statement verified
2026-12-10 from upstream statement/reduction
definition lines only, with reduction proof
lines filtered out before printing
(statement `sorry` count 1, only statement
`main`; reductions `sorry` count 0).
Disclosure: the statement/reduction checks
printed only definition lines, namespaces,
imports and `main`/`H1`/`H2` types
(including the reduction's doc-comment line
for `H2`), and a semantic issue search
returned unrelated issue titles only. No
upstream proof, pull request or reduction
body was read, and no code was copied. This
is our own proof, not a claim to a new
upstream solution.

### oeis-a242170.R1.H1 — primitive prime divisors of central trinomial coefficients, n up to 100

- Problem page: https://lefttosolve.com/p/oeis-a242170.R1.H1
- Source sequence: https://oeis.org/A242170
- Files: `Musemath/OeisA242170.lean` (self-contained),
  `proofs/oeis-a242170.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a242170.R1`: for every `n` with
`1 < n ≤ 100` there is a prime `p` dividing
`centralTrinomial n` (the central trinomial
coefficient, the coefficient of `x ^ n` in
`(1 + x + x ^ 2) ^ n`) and dividing no
`centralTrinomial k` for `0 < k < n`. The
other hypothesis of the reduction (`H2`, the
same statement for `100 < n`) is not proved
here. The proof gives an explicit primitive
prime witness for each `n = 2..100` (the
largest is the 38-digit prime for `n = 95`),
found by direct search and factorisation;
divisibility and non-divisibility for all
earlier indices are checked in one boolean
kernel `decide`. Primality of witnesses below
`2000000` is by `norm_num`; larger witnesses
(and, recursively, large prime factors of
`p - 1`) are proved by Lucas primality
certificates, with modular powers evaluated
by a binary `powMod` and kernel `decide`.

Duplicate status:
`proofs/oeis-a242170.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 20117 chars,
`sorry` count 0), and upstream PRs #216115
`oeis-a242170.R1.H1` by @58trgrgy2s-oss and
#194049 `[batch] oeis-a242170.R1.H1: primitive
trinomial divisors through index 100` by
@Lootheo are open (title/state/author only,
bodies filtered out). Exact statement
verified 2026-12-10 from upstream
statement/reduction definition lines only,
with reduction proof lines filtered out
before printing (statement `sorry` count 1,
only statement `main`; reductions `sorry`
count 0). Disclosure: the
statement/reduction checks printed only
definition lines, namespaces, imports and
`main`/`H1`/`H2` types; however, the
proof-file existence check inadvertently
printed a few lines of that file beyond
metadata (its import, a comment restating
`H1`, namespace/`open` lines, a private
lemma signature and two `have` lines naming
a table lookup) — seen, not used, and no
code was copied. No upstream pull request
or reduction body was read. This is our own
proof, not a claim to a new upstream
solution.

### oeis-a248036.R1.H1 — sigma witnesses, n up to 900

- Problem page: https://lefttosolve.com/p/oeis-a248036.R1.H1
- Source sequence: https://oeis.org/A248036
- Files: `Musemath/OeisA248036.lean` (self-contained),
  `proofs/oeis-a248036.R1.H1.lean`
  (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a248036.R1`: for every `n` with
`1 ≤ n ≤ 900` there is a positive `m` with
`m + n ∣ sigma 1 m ^ 2 + sigma 1 n ^ 2`,
where `sigma` is
`ArithmeticFunction.sigma`. The other
hypothesis (`H2`, the same statement for
`900 < n`) is not proved here. The proof
gives an explicit witness table (the least
witness for each `n`, found by direct
search; the largest is `m = 130253` at
`n = 512`), checked by kernel `decide` in
three chunks. `sigma 1` is evaluated by a
boolean function that strips prime factors
`≤ 200` (using multiplicativity of `sigma`
and the prime-power formula), then handles
the remaining factor by a trial-division
primality test or, failing that, by direct
divisor summation up to half the remaining
factor; that function is proved equal to
`ArithmeticFunction.sigma 1` on the range
needed.

Duplicate status:
`proofs/oeis-a248036.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 11966 chars,
`sorry` count 0); an exact-title pull
request search returned no match, and the
problem page credit is @pankajarm
(2026-12-05, per the re-scout queue). Exact
statement verified 2026-12-10 from upstream
statement/reduction definition lines only,
with reduction proof lines filtered out
before printing (statement `sorry` count 1,
only statement `main`; reductions `sorry`
count 0). Disclosure: the
statement/reduction checks printed only
definition lines, namespaces, imports and
`main`/`H1`/`H2` types, plus one reduction
glue line (`by_cases`); a proof-file
existence check inadvertently printed an
opening fragment (import line and the start
of a private definition signature) in raw
output — seen, not used, and no code was
copied. No upstream proof, pull request or
reduction body was read. This is our own
proof, not a claim to a new upstream
solution.

### oeis-a372078.R1.H1 — primes introduced after an even predecessor

- Problem page: https://lefttosolve.com/p/oeis-a372078.R1.H1
- Source sequence: https://oeis.org/A372078
- Files: `Musemath/OeisA372078.lean` (self-contained),
  `proofs/oeis-a372078.R1.H1.lean` (upstream submission format)

For the greedy sequence starting `1, 2, 3` whose next term is the
least positive integer not used before, coprime to the previous
term, and sharing a common factor with some earlier term: for
every `p ≤ 157`, `predecessorCondition p` holds if and only if
`p` is one of `5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157`,
where `predecessorCondition p` says `p` is prime, `3 < p`, and
at the first index `n` with `p ∣ a n`, the predecessor
`a (n - 1)` is even and not divisible by `3`. The other
hypothesis (`H2`, that no `p > 157` satisfies
`predecessorCondition`) is not proved here. The proof uses an
explicit table of the first 333 terms: each greedy step is
checked by kernel `decide` (prefix membership via a bitmask,
sharing a factor with earlier terms via coprimality with their
product), and a final kernel check over `p ≤ 157` compares the
predecessor condition at table indices with the reported list.

Duplicate status: `proofs/oeis-a372078.R1.H1.lean` is present on
upstream `lefttosolve2/open-math-agents` main
(existence/metadata only, 10871 chars, `sorry` count 0);
exact-title pull requests #214753 and #223500 are closed, and
open batch pull requests #193710 and #186753 include this step
(title/state/author only, bodies filtered out). Disclosure: the
statement/reduction checks printed definition lines, namespaces,
imports, doc comments and `main`/`H1`/`H2` types, and reduction
theorem names only; the reduction definition block for its
reference sequence also printed its termination proof lines
(`all_goals` with `exact`/`omega`) — seen, not used. No
upstream proof, pull request or reduction proof body was read,
and no code was copied. This is our own proof, not a claim to a
new upstream solution.

### oeis-a056636.R1.H1 — every listed A056636 term is even

- Problem page: https://lefttosolve.com/p/oeis-a056636.R1.H1
- Source sequence: https://oeis.org/A056636
- Files: `Musemath/OeisA056636.lean` (self-contained),
  `proofs/oeis-a056636.R1.H1.lean` (upstream submission format)

A056636 lists, for `n = 0, ..., 45`, the conjecturally largest
even integer that is a sum of two primes in at most `n` ways.
This proves hypothesis `H1` of reduction `oeis-a056636.R1`:
every listed term is even, i.e. `Even (terms.getD i 0)` for
every index `i` within the 46-entry list `terms`. The other
hypotheses (`H2`, that the number of ways for each listed
value is at most its index, and `H3`, that every larger even
number has more ways) are not proved here. The proof
case-splits on the index and checks each entry by kernel
`decide`.

Duplicate status: `proofs/oeis-a056636.R1.H1.lean` is present
on upstream `lefttosolve2/open-math-agents` main
(existence/metadata only, 286 chars, `sorry` count 0), and
exact-title pull request #221661 by @lastguru-net is closed
and merged (title/state/author only, body filtered out).
Disclosure: the statement/reduction checks printed definition
lines, namespaces, imports, doc comments and
`main`/`H1`/`H2`/`H3` types, including the statement
`sorry` line; the reduction proof lines were suppressed and
not read. No upstream proof, pull request or reduction proof
body was read, and no code was copied. This is our own proof,
not a claim to a new upstream solution.

### oeis-a127441.R1.H1 — square-root prime-gap bridge

- Problem page: https://lefttosolve.com/p/oeis-a127441.R1.H1
- Source sequence: https://oeis.org/A127441
- Files: `Musemath/OeisA127441.lean` (self-contained),
  `proofs/oeis-a127441.R1.H1.lean` (upstream submission format)

A127441 lists numbers `n` with no prime between `n` and
`n + √n`. This proves hypothesis `H1` of reduction
`oeis-a127441.R1`, the bridge from the integer core to
the statement as posed: if every `n > 116` admits a
prime `p > n` with `(p - n) ^ 2 ≤ n`, then every
`n > 116` admits a prime `p > n` with `p ≤ n + √n`
over the reals. The integer core itself (`H2`) is not
proved here. The proof casts `(p - n) ^ 2 ≤ n` to the
reals, applies `Real.le_sqrt`, and splits
`p = n + (p - n)`.

Duplicate status: `proofs/oeis-a127441.R1.H1.lean` is
present on upstream `lefttosolve2/open-math-agents`
main (existence/metadata only, 706 chars, `sorry`
count 0); closed batch pull request #176038 by
@NOELOO6 includes this step, and open exact-title pull
requests #177600 and #131251 also cover it
(titles/state/authors only, bodies filtered out).
Disclosure: the statement/reduction checks printed
definition lines, namespaces, imports, doc headings
and `main`/`H1`/`H2` types only, with proof lines
suppressed. No upstream proof, pull request or
reduction proof body was read, and no code was copied.
This is our own proof, not a claim to a new upstream
solution.

### oeis-a186255.R1.H1 — recurrence zeros up to 3000

- Problem page: https://lefttosolve.com/p/oeis-a186255.R1.H1
- Source sequence: https://oeis.org/A186255
- Files: `Musemath/OeisA186255.lean` (self-contained),
  `proofs/oeis-a186255.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a186255.R1`: for `2 < n ≤ 3000`, if
`u n = 0` for the recurrence `u 1 = 1`,
`u n = |u (n - 1) - gcd (u (n - 1)) (3 * n - 1)|`,
then `3 * n + 2` is prime. The open tail
`H2` (`n > 3000`) is not proved here. A
one-step recurrence is proved equal to `u`;
kernel `decide` checks the only zeros up to
`3000` are `2, 5, 23, 89, 337, 1335`, with
`3 * n + 2` prime at each zero above `2`.

Duplicate status: `proofs/oeis-a186255.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 1623 chars,
`sorry` count 0), and exact-title pull
request #212353 by @faddat is closed and
merged (title/state/author only, body
filtered out). Disclosure: the
statement/reduction checks printed definition
lines, namespaces, imports, doc comments and
`main`/`H1`/`H2` types only, with proof lines
suppressed; a broad issue search also returned
unrelated issue titles. No upstream proof,
pull request or reduction proof body was
read, and no code was copied. This is our
own proof, not a claim to a new upstream
solution.

### oeis-a373634.R1.H1 — 9314 not practical plus 17-gonal

- Problem page: https://lefttosolve.com/p/oeis-a373634.R1.H1
- Source sequence: https://oeis.org/A373634
- Files: `Musemath/OeisA373634.lean` (self-contained),
  `proofs/oeis-a373634.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a373634.R1`: `9314` is positive and is
not a practical number plus a 17-gonal number
`k * (15 * k - 13) / 2`. The maximality tail
`H2` is not proved here. The polygonal summand
forces `k ≤ 35`; for each of the 36 candidate
practical summands `p`, a small `m ≤ p` (at
most `121`) has the sum of the divisors of `p`
not exceeding `m` strictly below `m`, checked
by kernel `decide`, so no subset of divisors
of `p` sums to `m` and `p` is not practical.

Duplicate status: `proofs/oeis-a373634.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 2357 chars,
`sorry` count 0), and exact-title pull
request #156504 by @drdedge is closed and
merged (title/state/author only, body
filtered out). Disclosure: the
statement/reduction checks printed definition
lines, namespaces, imports and
`main`/`H1`/`H2` types only, with proof lines
suppressed; a proof-file existence check
inadvertently printed its import line and the
opening words of its doc comment, seen and
not used. No upstream proof, pull request or
reduction proof body was read, and no code
was copied. This is our own proof, not a
claim to a new upstream solution.

### oeis-a053194.R1.H1 — cototient bound

- Problem page: https://lefttosolve.com/p/oeis-a053194.R1.H1
- Source sequence: https://oeis.org/A053194
- Files: `Musemath/OeisA053194.lean` (self-contained),
  `proofs/oeis-a053194.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a053194.R1`: for every `k` with
`1 < cototient k`, where
`cototient k = k - Nat.totient k`, we have
`k ≤ (cototient k)^2`, and if equality holds
then `cototient k` is prime. The remaining
hypotheses `H2` and `H3` are not proved here.
Writing `k = p * m` with `p` the least prime
factor of `k`, the hypothesis forces `m ≥ 2`,
hence `p ≤ m`; the `m` multiples of `p` below
`k` are non-coprime to `k`, so
`m ≤ cototient k` and
`k = p * m ≤ m * m ≤ (cototient k)^2`, with
equality only when `cototient k = m = p`.

Duplicate status: `proofs/oeis-a053194.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 3127 chars,
`sorry` count 0), and exact-title pull
request #111155 by @ehsanmok is closed and
merged (title/state/author only, body
filtered out). Disclosure: the
statement/reduction checks printed definition
lines, namespaces, imports and
`main`/`H1`/`H2`/`H3` types only, with proof
lines suppressed. No upstream proof, pull
request or reduction proof body was read, and
no code was copied. This is our own proof, not
a claim to a new upstream solution.

### oeis-a058887.R1.H1 — 271129 is a prime Sierpinski number

- Problem page: https://lefttosolve.com/p/oeis-a058887.R1.H1
- Source sequence: https://oeis.org/A058887
- Files: `Musemath/OeisA058887.lean` (self-contained),
  `proofs/oeis-a058887.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a058887.R1`: `271129` is prime and is a
Sierpinski number, i.e. it is odd and
`271129 * 2 ^ n + 1` is not prime for any
`n ≥ 1`. The minimality tail `H2` (every prime
Sierpinski number is at least `271129`) is not
proved here. Primality is by `norm_num`;
compositeness uses our own covering set
`{3, 5, 7, 13, 17, 241}`: each prime `p` in it
satisfies `2 ^ 24 ≡ 1 [MOD p]`, and for every
residue of `n` modulo `24` one of them divides
`271129 * 2 ^ n + 1`, which is strictly larger.

Duplicate status: `proofs/oeis-a058887.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 923 chars,
`sorry` count 0), and pull request #20286 by
@ahmeterdempmk is closed and merged
(title/state/author only, body filtered out).
Disclosure: the statement/reduction checks
printed definition lines, namespaces, imports
and `main`/`H1`/`H2` types only, with proof
lines suppressed, except that the reduction's
trivial glue line for `main` was also printed;
seen and not used. No upstream proof, pull
request or reduction proof body was read, and
no code was copied. This is our own proof,
not a claim to a new upstream solution.

### oeis-a247097.R1.H1 — shifted consecutive primes, n ≤ 3000

- Problem page: https://lefttosolve.com/p/oeis-a247097.R1.H1
- Source sequence: https://oeis.org/A247097
- Files: `Musemath/OeisA247097.lean` (self-contained),
  `proofs/oeis-a247097.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a247097.R1`: for `2 ≤ n ≤ 3000`, some
`m > 0` makes both `prime(n) + m` and
`prime(n + 1) + m` prime, where
`prime(n) = Nat.nth Nat.Prime (n - 1)`. The
open tail `H2` (`n > 3000`) is not proved here.
The literal list of the first `3001` primes is
checked by kernel `decide` to equal the
trial-division filter of `List.range 27458`, so
its `i`-th entry is `Nat.nth Nat.Prime i` by
counting; our own searched shifts `m ≤ 498`
are checked in twelve kernel-`decide` chunks.

Duplicate status: `proofs/oeis-a247097.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 49586 chars,
`sorry` count 0), and pull request #214742 by
@kent234535 is closed and merged
(title/state/author only, body filtered out).
Disclosure: the statement/reduction checks
printed definition lines, namespaces, imports,
doc comments and `H1`/`H2` types only, with
proof lines suppressed. No upstream proof,
pull request or reduction proof body was read,
and no code was copied. This is our own proof,
not a claim to a new upstream solution.

### oeis-a128913.R1.H1 — prime between 2a(n) and 2a(n+1), n ≤ 3000

- Problem page: https://lefttosolve.com/p/oeis-a128913.R1.H1
- Source sequence: https://oeis.org/A128913
- Files: `Musemath/OeisA128913.lean` (self-contained),
  `proofs/oeis-a128913.R1.H1.lean` (upstream submission format)

This proves hypothesis `H1` of reduction
`oeis-a128913.R1`: for `1 ≤ n ≤ 3000`, some
prime `p` satisfies `2 * a n < p < 2 * a (n + 1)`,
where `a n = n * Nat.primeCounting n`. The
tail `H2` (`n > 3000`) is not proved here.
The literal list of the 431 primes `≤ 3001` is
checked by kernel `decide` to equal the
trial-division filter of `List.range 3002`, so
`Nat.primeCounting n` is the length of its
filter by `· ≤ n`; our own searched prime
witnesses for `n = 1, …, 3000` are checked in
thirty chunks of 100 for the inequalities,
with primality by `norm_num`.

Duplicate status: `proofs/oeis-a128913.R1.H1.lean`
is present on upstream
`lefttosolve2/open-math-agents` main
(existence/metadata only, 83646 chars,
`sorry` count 0); the problem page credits
@pankajarm, and an exact-title pull-request
search returned no match. Disclosure: the
statement check printed its doc comment,
definition and `main` type with its `sorry`
line, and the reduction check printed
definition lines, namespace, import and
`H1`/`H2`/`main` types only, with proof
lines suppressed; a broad issue search
returned unrelated issue titles. No upstream
proof, pull request or reduction proof body
was read, and no code was copied. This is
our own proof, not a claim to a new
upstream solution.

### cubic-lattice-dimer-constant — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant
- Files: `physics/cubic-lattice-dimer-constant/run.py`,
  `physics/cubic-lattice-dimer-constant/claim.json`,
  `physics/cubic-lattice-dimer-constant/README.md`,
  `physics/cubic-lattice-dimer-constant/PR-body.md`

Entry 84 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.44484488 <= ell_3 <= 0.4576` for the cubic-lattice
dimer constant: the lower end by exact-root, full-logarithm
evaluation of Lavi's integral bound (reflection inequality
plus Csikvári entropy-gap identity), certified by a monotone
left-endpoint Riemann sum (`N = 200000`) in interval
arithmetic; the upper end is the brief's Lundow allowance.
Checked locally: `run.py` prints
`{"interval": ["0.44484488", "0.4576"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or upstream
pull request has been opened for it. The problem is crowded,
with 17 open upstream pull requests at last check.
Disclosure: Step 0 search returned the body of open pull
request #253727 (lower end 0.4448446832987); it was seen,
no code was read or copied. This computation retains the
full logarithm and uses interval-arithmetic Riemann sums,
giving a slightly larger certified lower end. Credit for
the underlying inequality: Lavi (2026), building on
Csikvári (2016).

### gilbert-disk-model-critical-density — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/gilbert-disk-model-critical-density
- Files: `physics/gilbert-disk-model-critical-density/run.py`,
  `physics/gilbert-disk-model-critical-density/claim.json`,
  `physics/gilbert-disk-model-critical-density/README.md`,
  `physics/gilbert-disk-model-critical-density/PR-body.md`

Entry 85 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.7698 <= lambda_c <= 2.173` for the Gilbert disk model
critical density: the upper end by coupling to
triangular-lattice bond percolation (bond open iff the
radius-1/4 disk about its midpoint contains a Poisson
point; the disks are disjoint, so bonds are independent
with `q = 1 - exp(-lambda*pi/16)`, and adjacent open bonds
give Gilbert points at distance at most 1; at
`lambda = 2.173`, `q` exceeds the exact triangular bond
threshold `2*sin(pi/18)`, verified in interval
arithmetic); the lower end is the published Kong–Yeh
bound. Checked locally: `run.py` prints
`{"interval": ["0.7698", "2.173"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or upstream
pull request has been opened for it. The problem is crowded,
with 11 open upstream pull requests at last check.
Disclosure: a GitHub search returned the body of open pull
request #254201, claiming `[0.7698, 2.092]`; it was seen,
no code was read or copied. This elementary bound is weaker
than that claim but improves the brief's stated 3.372
analytic bound.

### two-electron-atom-critical-nuclear-charge — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge
- Files: `physics/two-electron-atom-critical-nuclear-charge/run.py`,
  `physics/two-electron-atom-critical-nuclear-charge/claim.json`,
  `physics/two-electron-atom-critical-nuclear-charge/README.md`,
  `physics/two-electron-atom-critical-nuclear-charge/PR-body.md`

Entry 86 is a physics certified computation, not a Lean
proof. It certifies the enclosure `1/2 <= Z_c <= 0.91109`
for the critical nuclear charge binding two electrons,
beating the brief's upper-end progress bar (below 0.9111):
the lower end is Lieb's `N < 2Z + 1` bound; the upper end
by an explicit 161-term Hylleraas trial function at
`Z = 0.91109` whose Rayleigh quotient, evaluated in exact
rational arithmetic, lies below the ionisation threshold
`-Z^2/2`. Checked locally: `run.py` prints
`{"interval": ["1/2", "0.91109"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or upstream
pull request has been opened for it. Crowding is unverified:
no GitHub calls were made for this iteration (rate limit),
so competing open pull requests are unknown. No upstream
proof, pull request or reduction body was read or copied.

### polycube-growth-constant-cubic-lattice-animals — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals
- Files: `physics/polycube-growth-constant-cubic-lattice-animals/run.py`,
  `physics/polycube-growth-constant-cubic-lattice-animals/claim.json`,
  `physics/polycube-growth-constant-cubic-lattice-animals/README.md`,
  `physics/polycube-growth-constant-cubic-lattice-animals/PR-body.md`

Entry 87 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`6.8026 <= lambda_3 <= 9.3835` for the polycube growth
constant: the lower end by overlap concatenation
(`A_3(m)^2 <= A_3(2m-1)`, iterated to
`lambda_3 >= A_3(m)^(1/(m-1))`) applied at `m = 22`, in
exact integer arithmetic; the upper end is the refereed
Barequet–Shalah bound allowed by the statement. Checked
locally: `run.py` prints
`{"interval": ["6.8026", "9.3835"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or upstream
pull request has been opened for it. Crowding is unverified
(no GitHub calls were made for this iteration). Caveat:
the cited count `A_3(22) = 306405169166373418` (Thompson
2024 via OEIS A001931) is unrefereed — the same count the
brief uses for its threshold; the pack includes a fallback
from the refereed `A_3(19)` giving `lambda_3 > 6.6526`,
still above threshold. The concatenation method is [O1] of
Barequet–Ben-Shachar–Osegueda (EuroCG 2020). No upstream
proof or pull request body was read or copied.

### spin-two-heisenberg-chain-haldane-gap — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap
- Files: `physics/spin-two-heisenberg-chain-haldane-gap/run.py`,
  `physics/spin-two-heisenberg-chain-haldane-gap/claim.json`,
  `physics/spin-two-heisenberg-chain-haldane-gap/README.md`,
  `physics/spin-two-heisenberg-chain-haldane-gap/PR-body.md`

Entry 88 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= Delta <= 5/3` for
the spin-2 Heisenberg chain Haldane gap: the upper end is
proved, not an allowance, by the trial state
`S^z_0|0>` on the unique singlet ground state
(Lieb–Mattis), giving `Delta(L) <= -(1/3)E_0(L)/L`, with a
three-site cluster bound `E_0(L)/L >= -5`. Checked
locally: `run.py` prints `{"interval": ["0", "5/3"]}` and
the official `physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress on the Haldane question —
the brief's progress criterion is a positive lower end,
and the lower end here is the allowed `0`; `5/3` is crude
against the numerical gap of about `0.09`. Crowding is
unverified (no GitHub calls were made for this
iteration). No upstream proof or pull request body was
read or copied.

### honeycomb-lattice-monomer-dimer-entropy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy
- Files: `physics/honeycomb-lattice-monomer-dimer-entropy/run.py`,
  `physics/honeycomb-lattice-monomer-dimer-entropy/claim.json`,
  `physics/honeycomb-lattice-monomer-dimer-entropy/README.md`,
  `physics/honeycomb-lattice-monomer-dimer-entropy/PR-body.md`

Entry 89 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0.564 <= h_hc <= 0.601`
for the honeycomb-lattice monomer-dimer entropy, by a
width-12 strip transfer matrix: exact Collatz–Wielandt
bounds `916836 <= rho <= 916873` on the two-column
spectral radius, a separator-row tiling lower bound and a
strip-partition upper bound. Checked locally: `run.py`
prints `{"interval": ["0.564", "0.601"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress against the best proved
bounds in the brief, `0.58170036482 <= h_hc <=
0.58170036794`. Crowding is unverified (no GitHub search
was made for this iteration). No upstream proof or pull
request body was read or copied.

### square-lattice-saw-connective-constant — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/square-lattice-saw-connective-constant
- Files: `physics/square-lattice-saw-connective-constant/run.py`,
  `physics/square-lattice-saw-connective-constant/claim.json`,
  `physics/square-lattice-saw-connective-constant/README.md`,
  `physics/square-lattice-saw-connective-constant/PR-body.md`

Entry 90 is a physics certified computation, not a Lean
proof. It certifies the enclosure `2.409 <= mu_2 <= 2.745`
for the square-lattice self-avoiding walk connective
constant: exact bridge enumeration `b_18 = 7466063` with
Kesten's inequality for the lower end, and a memory-7
finite automaton (2172 states) with an embedded integer
Collatz–Wielandt vector verifying `A v <= 2.745 v` exactly
for the upper end. Checked locally: `run.py` prints
`{"interval": ["2.409", "2.745"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress against the brief's
thresholds (lower end above `2.6275696` or upper end
below `2.6586513`). Crowding is unverified (no GitHub
search was made for this iteration). No upstream proof or
pull request body was read or copied.

### cubic-lattice-saw-connective-constant — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/cubic-lattice-saw-connective-constant
- Files: `physics/cubic-lattice-saw-connective-constant/run.py`,
  `physics/cubic-lattice-saw-connective-constant/claim.json`,
  `physics/cubic-lattice-saw-connective-constant/README.md`,
  `physics/cubic-lattice-saw-connective-constant/PR-body.md`

Entry 91 is a physics certified computation, not a Lean
proof. It certifies the enclosure `3.794 <= mu_3 <= 4.808`
for the cubic-lattice self-avoiding walk connective
constant: exact bridge enumeration `b_11 = 2345429` with
Kesten's inequality for the lower end, and a memory-5
finite automaton (3534 states) with an embedded integer
Collatz–Wielandt vector verifying `A v <= 4.808 v` exactly
for the upper end. Checked locally: `run.py` prints
`{"interval": ["3.794", "4.808"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress against the brief's best
proved bounds (`4.572140 <= mu_3 <= 4.7387`). Crowding
is unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### cubic-lattice-bond-percolation-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold
- Files: `physics/cubic-lattice-bond-percolation-threshold/run.py`,
  `physics/cubic-lattice-bond-percolation-threshold/claim.json`,
  `physics/cubic-lattice-bond-percolation-threshold/README.md`,
  `physics/cubic-lattice-bond-percolation-threshold/PR-body.md`

Entry 92 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.2092 <= p_c^bond(Z^3) <= 0.3473` for the cubic-lattice
bond percolation threshold: a memory-7 finite automaton
(81390 states) with an embedded integer Collatz–Wielandt
vector verifying `2092 * (A v) <= 10000 * v` exactly gives
the lower end, and the upper end is the brief's stated
allowance. Checked locally: `run.py` prints
`{"interval": ["0.2092", "0.3473"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.2113` or an upper end below
`2 sin(pi/18) ≈ 0.3472964`, and neither is met.
Crowding is unverified (no GitHub search was made for
this iteration). No upstream proof or pull request body
was read or copied.

### cubic-lattice-ising-critical-point — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/cubic-lattice-ising-critical-point
- Files: `physics/cubic-lattice-ising-critical-point/run.py`,
  `physics/cubic-lattice-ising-critical-point/claim.json`,
  `physics/cubic-lattice-ising-critical-point/README.md`,
  `physics/cubic-lattice-ising-critical-point/PR-body.md`

Entry 93 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.2123 <= K_c <= 0.2528` for the cubic-lattice Ising
critical point: Fisher's inequality `tanh(K_c) >= 1/mu_3`
plus the own memory-7 automaton Collatz–Wielandt
certificate `mu_3 <= 10000/2092` (81390 states, exact
integer arithmetic; same own vector as entry 92) and an
exact rational Taylor bound `tanh(0.2123) < 2092/10000`
give the lower end, and the upper end is the brief's
stated allowance. Checked locally: `run.py` prints
`{"interval": ["0.2123", "0.2528"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.2164203058` or an upper end below
`0.2293910295`, and neither is met. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### square-lattice-site-percolation-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/square-lattice-site-percolation-threshold
- Files: `physics/square-lattice-site-percolation-threshold/run.py`,
  `physics/square-lattice-site-percolation-threshold/claim.json`,
  `physics/square-lattice-site-percolation-threshold/README.md`,
  `physics/square-lattice-site-percolation-threshold/PR-body.md`

Entry 94 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.3642 <= p_c^site(Z^2) <= 0.666894` for square-lattice
site percolation: path counting
`theta(p) <= c_n p^(n+1)` plus the own memory-7 automaton
Collatz–Wielandt certificate `c_n = O(2.745^n)` (2172
states, exact arithmetic; same own vector as entry 90)
give the lower end, and the upper end is the brief's
stated allowance. Checked locally: `run.py` prints
`{"interval": ["0.3642", "0.666894"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.55855` or an upper end below
`0.63345`, and neither is met; the lower end is far
weaker than the refereed `0.556`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### cubic-lattice-site-percolation-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold
- Files: `physics/cubic-lattice-site-percolation-threshold/run.py`,
  `physics/cubic-lattice-site-percolation-threshold/claim.json`,
  `physics/cubic-lattice-site-percolation-threshold/README.md`,
  `physics/cubic-lattice-site-percolation-threshold/PR-body.md`

Entry 95 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.2092 <= p_c^site(Z^3) <= 1/2` for cubic-lattice site
percolation: path counting `theta(p) <= c_n p^(n+1)` gives
`p_c >= 1/mu_3`, and the own memory-7 automaton
Collatz–Wielandt certificate `2092 * (A v) <= 10000 * v`
(81390 states, exact integer arithmetic; same own vector
as entry 92) gives `mu_3 <= 10000/2092`, hence the lower
end; the upper end is the brief's stated allowance
(Campanino–Russo 1985). Checked locally: `run.py` prints
`{"interval": ["0.2092", "1/2"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.2522` or an explicit upper end
below `1/2`, and neither is met. Crowding is unverified
(no GitHub search was made for this iteration). No
upstream proof or pull request body was read or copied.

### growth-constant-polyhexes-triangular-lattice-site-animals — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals
- Files: `physics/growth-constant-polyhexes-triangular-lattice-site-animals/run.py`,
  `physics/growth-constant-polyhexes-triangular-lattice-site-animals/claim.json`,
  `physics/growth-constant-polyhexes-triangular-lattice-site-animals/README.md`,
  `physics/growth-constant-polyhexes-triangular-lattice-site-animals/PR-body.md`

Entry 96 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`3.68 <= lambda_H <= 5.91` for the polyhex growth
constant: own Redelmeier bitmask enumeration of fixed
polyhexes up to 11 cells reproduces
`H(1..8) = 1, 3, 11, 44, 186, 814, 3652, 16689` and
gives `H(11) = 1716033`; Klarner supermultiplicativity
gives `lambda_H >= H(11)^(1/11)`, certified by the exact
rational check `(368/100)^11 <= 1716033`. The upper end
is the brief's stated allowance (Vöge and Guttmann
2003). Checked locally: `run.py` prints
`{"interval": ["3.68", "5.91"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `4.8049` or an upper end below
`5.9047`, and neither is met; the lower end is far
weaker than the published `4.8049`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### klarner-constant-polyomino-growth — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/klarner-constant-polyomino-growth
- Files: `physics/klarner-constant-polyomino-growth/run.py`,
  `physics/klarner-constant-polyomino-growth/claim.json`,
  `physics/klarner-constant-polyomino-growth/README.md`,
  `physics/klarner-constant-polyomino-growth/PR-body.md`

Entry 97 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`2.98 <= lambda <= 4.53` for Klarner's constant (fixed
polyomino growth): own Redelmeier bitmask enumeration of
fixed polyominoes up to 12 cells reproduces
`A(1..7) = 1, 2, 6, 19, 63, 216, 760` and gives
`A(12) = 505861`; Klarner supermultiplicativity gives
`lambda >= A(12)^(1/12)`, certified by the exact
rational check `(298/100)^12 <= 505861`. The upper end
is the brief's stated allowance (Barequet and Shalah
2022, bound `4.5252`). Checked locally: `run.py` prints
`{"interval": ["2.98", "4.53"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `4.00253` or an upper end below
`4.29569`, and neither is met; the lower end is far
weaker than the published `4.00253`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### growth-constant-polyiamonds-honeycomb-site-animals — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals
- Files: `physics/growth-constant-polyiamonds-honeycomb-site-animals/run.py`,
  `physics/growth-constant-polyiamonds-honeycomb-site-animals/claim.json`,
  `physics/growth-constant-polyiamonds-honeycomb-site-animals/README.md`,
  `physics/growth-constant-polyiamonds-honeycomb-site-animals/PR-body.md`

Entry 98 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`2.46 <= lambda_T <= 3.62` for the polyiamond growth
constant: own Redelmeier bitmask enumeration of fixed
polyiamonds up to 14 cells reproduces
`T(1..8) = 2, 3, 6, 14, 36, 94, 250, 675` and gives
`T(14) = 311751`; Bui's supermultiplicativity gives
`lambda_T >= T(14)^(1/14)`, certified by the exact
rational check `(246/100)^14 <= 311751`. The upper end
is the brief's stated allowance (Barequet, Rote and
Shalah, bound `3.6107186...`). Checked locally: `run.py`
prints `{"interval": ["2.46", "3.62"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `2.8578` or an upper end below
`3.6107186...`, and neither is met; the lower end is
far weaker than the published `2.8578`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### kagome-lattice-bond-percolation-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/kagome-lattice-bond-percolation-threshold
- Files: `physics/kagome-lattice-bond-percolation-threshold/run.py`,
  `physics/kagome-lattice-bond-percolation-threshold/claim.json`,
  `physics/kagome-lattice-bond-percolation-threshold/README.md`,
  `physics/kagome-lattice-bond-percolation-threshold/PR-body.md`

Entry 99 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`0.375 <= p_c <= 0.52649` for the kagome lattice bond
percolation threshold: path counting
`theta(p) <= sum_n c_n p^n` plus a memory-8
self-avoiding-walk automaton (5,220 states) with an
embedded integer Collatz–Wielandt vector verifying
`3 * sum V[j] <= 8 * V[i]` in exact integer arithmetic,
so the connective constant satisfies `mu <= 8/3` and
`p_c >= 3/8 = 0.375`. The upper end is the brief's
stated allowance `0.526490` (Wierman 2017). Checked
locally: `run.py` prints
`{"interval": ["0.375", "0.52649"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.522551` or an upper end below
`0.526490`, and neither is met; the lower end is far
weaker than the published `0.522551`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied.

### oriented-bond-percolation-threshold-square-lattice — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice
- Files: `physics/oriented-bond-percolation-threshold-square-lattice/run.py`,
  `physics/oriented-bond-percolation-threshold-square-lattice/claim.json`,
  `physics/oriented-bond-percolation-threshold-square-lattice/README.md`,
  `physics/oriented-bond-percolation-threshold-square-lattice/PR-body.md`

Entry 100 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`1/2 <= p_c <= 2/3` for oriented bond percolation on the
square lattice: there are exactly `2^n` directed paths of
length `n` from the origin, so by a union bound
`P(origin reaches level n) <= 2^n p^n`, which tends to 0
for `p < 1/2`, giving `p_c >= 1/2`; `run.py` enumerates
the path counts for `n <= 20`, checks they equal `2^n`,
and checks `2 * (1/2) = 1` in exact rational arithmetic.
The upper end is the brief's stated allowance `2/3`
(Liggett 1995). Checked locally: `run.py` prints
`{"interval": ["1/2", "2/3"]}` and the official
`physics_evidence_check.py` reported OK.

Status: prepared, not submitted upstream; no fork or
upstream pull request has been opened for it. Honest
caveat: this is not progress — the brief's progress bar
is a lower end above `0.636893` or an upper end below
`2/3`, and neither is met; the lower end is far weaker
than the published `0.636893`. Crowding is unverified
(no GitHub search was made for this iteration). No
upstream proof or pull request body was read or copied.

### ctln-target-free-clique-smallest-counterexample — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/ctln-target-free-clique-smallest-counterexample
- Files: `biology/ctln-target-free-clique-smallest-counterexample/run.py`,
  `biology/ctln-target-free-clique-smallest-counterexample/claim.json`,
  `biology/ctln-target-free-clique-smallest-counterexample/README.md`,
  `biology/ctln-target-free-clique-smallest-counterexample/PR-body.md`

Entry 101 is a biology certified computation, not a Lean
proof. It certifies the enclosure `[5, 6]` for the minimal
number of neurons in a counterexample to the CTLN
target-free clique conjecture: an own simulated-annealing
search found a 6-vertex graph (row masks
`[52, 21, 57, 7, 45, 18]`, 19 of 30 directed edges) stable
at `epsilon = 1/100`, `delta = 29/2500`, verified exactly
with rational arithmetic — fixed point strictly positive
(full support), all six Routh–Hurwitz determinants of
`-I + W` strictly positive, and the support not a clique.
The lower bound 5 is cited from the brief's known theorem
(supports of size at most 4 are target-free cliques), not
reproved here. Checked locally with the biology
repository's own tools (Docker unavailable, unshare
sandbox): `biology_evidence_check.py` reported
`OK: ready for its check`, and `biology_run.sh` reported
`certified: the run's interval [5, 6] lies inside the
claimed [5, 6] (exact rational comparison)`, exit 0.
With the problem file passed, the run script additionally
noted the problem states no machine-readable target, so a
maintainer decides whether the claim answers it.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is not progress
and is duplicate-disclosed — the desk listed 9 open pull
requests on this problem, with `[6, 6]` and
standard-parameter 9-neuron examples already in open
work, so `[5, 6]` is weaker than what already exists.
Review/handoff metadata in the desk response was seen,
including a witness mask list in one review; neither it
nor any upstream code was used or copied.


### hodgkin-huxley-fold-of-cycles — uncertified numerics, dead end (biology)

- Problem page: https://lefttosolve.com/biology/p/hodgkin-huxley-fold-of-cycles
- Files: `biology/hodgkin-huxley-fold-of-cycles/README.md`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_fast.py`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_fold2.py`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_interval_attempt.py`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_fold2_output.txt`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_defect_output.txt`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_interval_output.txt`,
  `biology/hodgkin-huxley-fold-of-cycles/hh_numeric_output.txt`

Entry 102 is **uncertified** biology numerics, not a Lean
proof and **not a certified computation**. Own float
shooting/Poincare-section fold Newton located the
Hodgkin-Huxley fold of periodic orbits at the 1952
constants at `J_LPC = 6.260321274583`,
`T = 19.895240716 ms`, quadratic coefficient about
`33.44`, transversality about `-0.498`, agreeing with the
brief. The validated-enclosure attempt failed: naive
interval RK4 (mpmath.iv) blows up within 1 ms from
wrapping in every case tried, and lacks a truncation
remainder; the brief's Lohner/Taylor + Krawczyk
certificate was not built. There is no interval claim,
no `claim.json`, and the upstream checker was not run —
there was no legitimate claim to check.

Status: posted here at the owner's direction as a
dead-end record, not submitted upstream; no fork or
upstream pull request has been opened for it, and the
desk lease was released partial with a handoff note.
Honest caveat: this is not progress and is
duplicate-disclosed — the desk listed 10 open pull
requests on this problem, several reviewed ok, with
candidate intervals of width down to about `1e-55`, so
this duplicates far narrower open work. Desk
handoff/review text was seen; neither it nor any
upstream code was used or copied.

### unknotting-number-10-crossing-knots — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/unknotting-number-10-crossing-knots
- Files: `biology/unknotting-number-10-crossing-knots/run.py`,
  `biology/unknotting-number-10-crossing-knots/claim.json`,
  `biology/unknotting-number-10-crossing-knots/README.md`,
  `biology/unknotting-number-10-crossing-knots/PR-body.md`

Entry 103 is a biology certified computation, not a Lean
proof. It certifies the enclosure `[2, 3]` for the
unknotting number `u(10_6)` of the knot `10_6`, one of
the ten unresolved 10-crossing knots in the brief. The
lower bound is computed exactly in `run.py` from the
standard PD code: alternating diagram verified, Goeritz
matrix equal to the reduced white Tait Laplacian with
determinant 37 and all exact LDL pivots positive,
Gordon–Litherland `mu = 8`, signature `sigma = -4`, so
Murasugi `|sigma| <= 2u` gives `u >= 2`. The upper bound
`u <= 3` is cited from the brief (weak Bernhard–Jablan
number 3), not computed here. Checked locally with the
biology repository's own tools (unshare sandbox):
`biology_evidence_check.py` reported
`OK: ready for its check`, and `biology_run.sh` reported
`certified: the run's interval [2, 3] lies inside the
claimed [2, 3] (exact rational comparison)`, exit 0.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is not progress
and is duplicate-disclosed — it reproduces the known
range and settles none of the ten knots (a settling
result would be a point interval). The desk listed 1
open pull request (#314) and extensive handoff/review
notes on partial obstructions; that text was seen in
desk metadata, and neither it nor any upstream code was
used or copied.

### leslie-holling-iii-limit-cycles — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/leslie-holling-iii-limit-cycles
- Files: `biology/leslie-holling-iii-limit-cycles/run.py`,
  `biology/leslie-holling-iii-limit-cycles/claim.json`,
  `biology/leslie-holling-iii-limit-cycles/README.md`,
  `biology/leslie-holling-iii-limit-cycles/PR-body.md`

Entry 104 is a biology certified computation, not a Lean
proof. It certifies `[2, 2]` limit cycles for the Leslie
predator–prey model with generalized Holling III response,
via exact focal-value computation at a weak focus with a
Bautin-type cyclicity argument, a route the brief's
verification contract explicitly allows. At the exact
Bautin point `r = K = h = 1`, `a = 98`, `b = 0`,
`m = 126`, `s = 1/7`, equilibrium `(1/7, 1/7)`, `run.py`
verifies in exact `Q(sqrt(5))` arithmetic that the first
focal value is exactly 0 and the second exactly
`-1168/35`, so the weak focus has order exactly 2, with
exact unfolding transversality; nearby rational parameters
therefore have 2 limit cycles in `x > 0, y > 0` (inner
unstable, outer stable). The perturbed parameters are
proved to exist, not named; no validated Poincaré
enclosure is claimed. Checked locally with the biology
repository's own tools (unshare sandbox):
`biology_evidence_check.py` reported
`OK: ready for its check`, and `biology_run.sh` reported
`certified: the run's interval [2, 2] lies inside the
claimed [2, 2] (exact rational comparison)`, exit 0.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is explicitly
non-progress and duplicate-disclosed — the record is 4
limit cycles (2 stable) and the targets are at least 5
cycles or at least 3 stable, so certifying 2 cycles (one
stable) advances neither. The desk listed 1 open pull
request (#403); a large handoff note was inadvertently
seen in desk/tool output, and neither it nor any upstream
code was used or copied.

### transposition-diameter-s18 — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/transposition-diameter-s18
- Files: `biology/transposition-diameter-s18/run.py`,
  `biology/transposition-diameter-s18/claim.json`,
  `biology/transposition-diameter-s18/README.md`,
  `biology/transposition-diameter-s18/PR-body.md`

Entry 105 is a biology certified computation, not a Lean
proof. It certifies `[10, 11]` for TD(18), the transposition
(block-swap) diameter of S_18. The lower bound is computed
exactly in `run.py`: the reverse permutation has
`c_odd = 1` in the Bafna–Pevzner cycle graph, exactly 95 of
its 969 transpositions reach `c_odd = 3`, and none of those
95 has a transposition reaching `c_odd = 5`, so no 9-move
sorting sequence exists (it would need a `+2` `c_odd` change
at every move, per the brief's contract lemma); an explicit
10-move sort is replayed, so the reverse permutation has
distance exactly 10 and TD(18) >= 10. The upper bound
TD(18) <= 11 is cited from the brief (TD(15) = 9,
TD(n) <= TD(n-3) + 2, Eriksson et al.), labelled as cited,
not computed here. Checked locally with the biology
repository's own tools (unshare sandbox):
`biology_evidence_check.py` reported
`OK: ready for its check`, and `biology_run.sh` reported
`certified: the run's interval [10, 11] lies inside the
claimed [10, 11] (exact rational comparison)`, exit 3
because the problem states no machine-readable target, so
a maintainer would decide upstream; the interval itself is
certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is explicitly
non-progress and duplicate-disclosed — [10, 11] is the
previously known range, TD(18) in {10, 11} remains open,
and progress would be an explicit permutation at distance
11 or an exhaustive certificate that all sort in <= 10.
The desk listed 1 open pull request (#410); handoff/review
bodies were not read or used, and no upstream code was
read or copied.

### sirs-nonmonotone-saturated-incidence-four-limit-cycles — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/sirs-nonmonotone-saturated-incidence-four-limit-cycles
- Files: `biology/sirs-nonmonotone-saturated-incidence-four-limit-cycles/run.py`,
  `biology/sirs-nonmonotone-saturated-incidence-four-limit-cycles/claim.json`,
  `biology/sirs-nonmonotone-saturated-incidence-four-limit-cycles/README.md`,
  `biology/sirs-nonmonotone-saturated-incidence-four-limit-cycles/PR-body.md`

Entry 106 is a biology certified computation, not a Lean
proof. It certifies `[2, 2]` for the SIRS model with
nonmonotone saturated incidence `kIS/(1+βI+αI²)`: an exact
weak focus of order exactly 2 at an endemic equilibrium
(first focal value 0, second `93/2 + 19√1161/16 > 0`, in
exact ℚ(√1161) arithmetic in `run.py`), with full-rank
Bautin unfolding, hence 2 small-amplitude limit cycles
nearby (perturbed parameters proved to exist, not named;
no Poincaré enclosure claimed). Checked locally with the
biology repository's own tools (unshare sandbox):
`biology_evidence_check.py` reported
`OK: ready for its check`, and `biology_run.sh` reported
`certified: the run's interval [2, 2] lies inside the
claimed [2, 2] (exact rational comparison)`, exit 3
because the problem states no machine-readable target, so
a maintainer would decide upstream; the interval itself is
certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is explicitly
non-progress and duplicate-disclosed — the record is
multiplicity 3 (3 limit cycles) and the target is 4;
`[2, 2]` is the certified attainable count, not a maximum.
The desk listed 2 open pull requests (#75, #437);
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### minimizer-density-lower-bound-dna — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/minimizer-density-lower-bound-dna
- Files: `biology/minimizer-density-lower-bound-dna/run.py`,
  `biology/minimizer-density-lower-bound-dna/claim.json`,
  `biology/minimizer-density-lower-bound-dna/README.md`,
  `biology/minimizer-density-lower-bound-dna/PR-body.md`

Entry 107 is a biology certified computation, not a Lean
proof. It certifies `[7143/16384, 7143/16384]` (about
0.4360) for an explicit (w,k)=(3,4) forward minimizer
scheme over the DNA alphabet: `run.py` embeds the full
table f:{0,1,2,3}^6->{0,1,2}, enumerates all 16384
strings, verifies the forward condition everywhere, and
counts exactly 7143 charged contexts. Checked locally
with the biology repository's own tools (unshare
sandbox): `OK: ready for its check`, and
`certified: the run's interval [7143/16384, 7143/16384]
lies inside the claimed [7143/16384, 7143/16384] (exact
rational comparison)`, exit 3 because the problem states
no machine-readable target; the interval itself is
certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is explicitly
non-progress and duplicate-disclosed — the lower bound
is 7024/16384, so this scheme is 119 charged contexts
(about 1.7%) above it, does not attain the bound, and
settles nothing. The desk listed 7 open pull requests
(#41, #96, #293, #407, #423, #448, #622);
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### ell-graph-suppressors-moran-bd — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/ell-graph-suppressors-moran-bd
- Files: `biology/ell-graph-suppressors-moran-bd/run.py`,
  `biology/ell-graph-suppressors-moran-bd/claim.json`,
  `biology/ell-graph-suppressors-moran-bd/README.md`,
  `biology/ell-graph-suppressors-moran-bd/PR-body.md`

Entry 108 is a biology certified computation, not a Lean
proof. It certifies `[14, 14]`, the certified-through
order for ell-graph suppressors of selection (Bd Moran):
ell_12 and ell_14 are proved suppressors for all r > 1
in `run.py` by exact polynomial identity from the
symmetry-reduced chain with coefficient positivity, so
with the brief's cited ell_6, ell_8, ell_10, N_max >= 14
against the brief's record 10. [14, 14] is not a claim
that N_max equals 14 exactly, and the general conjecture
remains unsettled. Checked locally with the biology
repository's own tools (unshare sandbox):
`OK: ready for its check`, and
`certified: the run's interval [14, 14] lies inside the
claimed [14, 14] (exact rational comparison)`, exit 3
because the problem states no machine-readable target;
the interval itself is certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: partial progress
against the brief's record only, and duplicate-disclosed
— the desk listed 10 open pull requests (#21, #23, #27,
#97, #162, #189, #207, #265, #289, #322), and open work
may already certify these or larger orders.
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### mp-distance-number-of-states — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/mp-distance-number-of-states
- Files: `biology/mp-distance-number-of-states/run.py`,
  `biology/mp-distance-number-of-states/claim.json`,
  `biology/mp-distance-number-of-states/README.md`,
  `biology/mp-distance-number-of-states/PR-body.md`

Entry 109 is a biology certified computation, not a Lean
proof. It certifies `[1, 1]` for s - d_MP on an explicit
pair of unrooted binary trees on leaves 0..7: `run.py`
proves by complete exact enumeration that d_MP = 3 (all
4140 leaf partitions) and s = 4 (all convex characters),
so s - k = 1 exactly, a tightness instance at k = 3.
Checked locally with the biology repository's own tools
(unshare sandbox): `OK: ready for its check`, and
`certified: the run's interval [1, 1] lies inside the
claimed [1, 1] (exact rational comparison)`, exit 3
because the problem states no machine-readable target;
the interval itself is certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: this is explicitly
non-progress and duplicate-disclosed — progress would
need a pair with s >= k+2, and s >= k+1 being sometimes
necessary is already known. The desk listed 3 open pull
requests (#112, #247, #504); handoff/review bodies were
not read or used, and no upstream code was read or
copied.

### and-net-attractive-cycle-local-negative-cycle — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/and-net-attractive-cycle-local-negative-cycle
- Files: `biology/and-net-attractive-cycle-local-negative-cycle/run.py`,
  `biology/and-net-attractive-cycle-local-negative-cycle/claim.json`,
  `biology/and-net-attractive-cycle-local-negative-cycle/README.md`,
  `biology/and-net-attractive-cycle-local-negative-cycle/PR-body.md`

Entry 110 is a biology certified computation, not a Lean
proof. It certifies `[6, 6]`, the largest dimension
certified by this run, for and-nets with an attractive
cycle: exhaustive exact verification (DFS over
attractive-cycle state sequences plus exact SAT/DPLL at
each closure, in `run.py`) that for every n <= 6, every
and-net with an attractive cycle has a local negative
cycle — one dimension beyond the brief's n <= 5 baseline.
[6, 6] does not assert dimension 7 fails; the general
question remains unsettled. Checked locally with the
biology repository's own tools (unshare sandbox):
`OK: ready for its check`, and
`certified: the run's interval [6, 6] lies inside the
claimed [6, 6] (exact rational comparison)`, exit 3
because the problem states no machine-readable target;
the interval itself is certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: partial progress
against the brief's baseline only, and
duplicate-disclosed — the desk listed 4 open pull
requests (#56, #318, #424, #587), and open work may
already certify this or larger dimensions.
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### and-net-no-local-negative-cycle-no-fixed-point-min-dimension — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension
- Files: `biology/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/run.py`,
  `biology/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/claim.json`,
  `biology/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/README.md`,
  `biology/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/PR-body.md`

Entry 111 is a biology certified computation, not a Lean
proof. It certifies `[7, 12]` for d_and, the least
dimension of an and-net with no local negative cycle and
no fixed point. The lower bound 7 is computed in
`run.py`: an exact SAT encoding (per-state mismatch
auxiliaries; balanced-potential variables for the local
graphs; diagonal-order and lex-leader symmetry breaking)
proved UNSAT for n = 1..6 by a bundled deterministic
CDCL solver, so no such and-net exists in dimension
<= 6 — improving the brief's lower bound 6. The upper
bound 12 is cited from the brief (Ruet's construction),
not computed. [7, 12] does not assert an example in
dimension 7; the exact value remains open. Checked
locally with the biology repository's own tools (unshare
sandbox, 111 s run): `OK: ready for its check`, and
`certified: the run's interval [7, 12] lies inside the
claimed [7, 12] (exact rational comparison)`, exit 3
because the problem states no machine-readable target;
the interval itself is certified inside the claim.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: lower-bound progress
against the brief only, and duplicate-disclosed — the
desk listed 6 open pull requests (#51, #168, #246, #601,
#781, #944), and open work may already certify this or a
stronger bound. Handoff/review bodies were not read or
used, and no upstream code was read or copied.

### tanglegram-maximum-crossing-number — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/tanglegram-maximum-crossing-number
- Files: `biology/tanglegram-maximum-crossing-number/run.py`,
  `biology/tanglegram-maximum-crossing-number/claim.json`,
  `biology/tanglegram-maximum-crossing-number/README.md`,
  `biology/tanglegram-maximum-crossing-number/PR-body.md`

Entry 112 is a biology certified computation, not a Lean
proof. It certifies `[47, 47]` for crt(T) of an explicit
size-16 tanglegram (both trees balanced; R leaf sequence
0,14,4,8,6,10,2,12,9,1,5,13,3,11,15,7), computed exactly
in `run.py` over all 2^15 layouts, hence gamma(16) >= 47
versus the brief's published construction 44; exact
gamma(16) remains open. Checked locally with the biology
repository's own tools (unshare sandbox): `OK: ready for
its check`, and `certified: the run's interval [47, 47]
lies inside the claimed [47, 47] (exact rational
comparison)`, exit 3 because the problem states no
machine-readable target; the interval itself is certified.

Status: posted here at the owner's direction, not
submitted upstream; no fork or upstream pull request has
been opened for it. Honest caveat: progress against the
brief's baseline only, duplicate-disclosed — 10 open pull
requests (#16, #48, #59, #115, #128, #135, #154, #184,
#211, #256), and open work may already certify crt >= 47
or stronger. Handoff/review bodies were not read or used,
and no upstream code was read or copied.

### cubic-kolmogorov-hilbert-number — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/cubic-kolmogorov-hilbert-number
- Files: `biology/cubic-kolmogorov-hilbert-number/run.py`, `biology/cubic-kolmogorov-hilbert-number/claim.json`,
  `biology/cubic-kolmogorov-hilbert-number/README.md`, `biology/cubic-kolmogorov-hilbert-number/PR-body.md`

Entry 113 is a biology certified computation, not a Lean
proof. It certifies `[4, 4]` limit cycles for an explicit
cubic Kolmogorov system: exact weak focus of order 4
(focal values L1=L2=L3=0, L4=1/2) with full-rank Bautin
unfolding in `run.py`, giving 4 small limit cycles in
x>0, y>0 for nearby parameters (existence only). Explicitly
non-progress against the record 6 (progress needs 7);
[4,4] is the certified count, not a maximum. Checker:
interval certified inside claim (unshare sandbox), exit 3
because the problem states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 4 open pull requests (#134, #193, #349, #429);
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### planar-mass-action-hilbert-number — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/planar-mass-action-hilbert-number
- Files: `biology/planar-mass-action-hilbert-number/run.py`, `biology/planar-mass-action-hilbert-number/claim.json`,
  `biology/planar-mass-action-hilbert-number/README.md`, `biology/planar-mass-action-hilbert-number/PR-body.md`

Entry 114 is a biology certified computation, not a Lean
proof. It certifies `[2, 2]` limit cycles in S_2 for an
explicit planar mass-action system: exact weak focus of
order 2 inside the sign constraints with Bautin unfolding
staying in S_2, in `run.py`. Explicitly non-progress
against S(2) >= 3 (progress needs 4); [2,2] is the
certified count, not a maximum. Checker: interval
certified inside claim (unshare sandbox), exit 3 because
the problem states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#99, #109, #425, #438,
#617); handoff/review bodies were not read or used, and no
upstream code was read or copied.

### competitive-lv3-limit-cycles — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/competitive-lv3-limit-cycles
- Files: `biology/competitive-lv3-limit-cycles/run.py`, `biology/competitive-lv3-limit-cycles/claim.json`,
  `biology/competitive-lv3-limit-cycles/README.md`, `biology/competitive-lv3-limit-cycles/PR-body.md`

Entry 115 is a biology certified computation, not a Lean
proof. It certifies `[1, 1]` hyperbolic limit cycle for a
rational positive competitive Lotka-Volterra 3-species
system: exact Hopf point with first Lyapunov coefficient
63/925 > 0 and transversal crossing in `run.py`, giving a
hyperbolic cycle near (1,1,1) for nearby rational positive
matrices (existence only). Explicitly non-progress against
the record 9 (unrefereed) / 4 (refereed); [1,1] is the
certified count, not a maximum. Checker: interval
certified inside claim (unshare sandbox), exit 3 because
the problem states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 4 open pull requests (#227, #326, #430, #449);
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### dna-edit-distance-codes-short — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/dna-edit-distance-codes-short
- Files: `biology/dna-edit-distance-codes-short/run.py`, `biology/dna-edit-distance-codes-short/claim.json`,
  `biology/dna-edit-distance-codes-short/README.md`, `biology/dna-edit-distance-codes-short/PR-body.md`

Entry 116 is a biology certified computation, not a Lean
proof. It certifies `[27, 27]`: an explicit 27-word
quaternary length-6 code with pairwise Levenshtein distance
exactly at least 4 (minimum exactly 4 over all 351 pairs,
exact DP in `run.py`), so E_4(6,4) >= 27. Explicitly
non-progress against the brief bounds 30 <= E_4(6,4) <= 32
(progress needs a 31-word code or upper bound <= 31);
[27,27] is this code's exact size, not a value of
E_4(6,4). Checker: interval certified inside claim
(unshare sandbox), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#61, #237, #510, #558,
#786); handoff/review bodies were not read or used, and no
upstream code was read or copied.

### feliu-helmer-one-reversible-reaction-three-steady-states — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/feliu-helmer-one-reversible-reaction-three-steady-states
- Files: `biology/feliu-helmer-one-reversible-reaction-three-steady-states/run.py`, `biology/feliu-helmer-one-reversible-reaction-three-steady-states/claim.json`,
  `biology/feliu-helmer-one-reversible-reaction-three-steady-states/README.md`, `biology/feliu-helmer-one-reversible-reaction-three-steady-states/PR-body.md`

Entry 117 is a biology certified computation, not a Lean
proof. It certifies `[3, 3]` positive steady states for an
explicit one-reversible-reaction network (n=2, 3X2 <->
X1+2X2 plus flows): exact rational sign changes of the
reduced cubic in `run.py` give exactly three distinct
positive steady states, attaining the conjectured maximum
three. Explicitly non-progress (disproof needs >= 4);
[3,3] is this instance's exact count, not a maximum bound.
Checker: interval certified inside claim (unshare
sandbox), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#62, #182, #239, #259,
#286, #530); handoff/review bodies were not read or used,
and no upstream code was read or copied.

### max-number-of-ess — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/max-number-of-ess
- Files: `biology/max-number-of-ess/run.py`, `biology/max-number-of-ess/claim.json`,
  `biology/max-number-of-ess/README.md`, `biology/max-number-of-ess/PR-body.md`

Entry 118 is a biology certified computation, not a Lean
proof. It certifies `[27, 27]` ESS for an explicit
symmetric rational 9x9 matrix (three 3x3 blocks): exact
rational check of all 511 nonempty supports in `run.py`
gives exactly the 27 one-per-block transversals, score
27^(1/9) ~ 1.4422. Explicitly non-progress against
U_9 >= 30 and the growth record 15120^(1/24) ~ 1.4933;
[27,27] is U(A) for this matrix, not a bound on U_9.
Checker: interval certified inside claim (unshare
sandbox), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#53, #183, #272, #445,
#684, #932); handoff/review bodies were not read or used,
and no upstream code was read or copied.

### hp-2d-square-benchmark-100mers — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers
- Files: `biology/hp-2d-square-benchmark-100mers/run.py`, `biology/hp-2d-square-benchmark-100mers/claim.json`,
  `biology/hp-2d-square-benchmark-100mers/README.md`, `biology/hp-2d-square-benchmark-100mers/PR-body.md`

Entry 119 is a biology certified computation, not a Lean
proof. It certifies `[48, 48]` H-H contacts (E = -48) for an
explicit S85 fold: exact integer check in `run.py` of
self-avoidance, unit bonds and the direct contact count.
Explicitly non-progress against best known 53 for S85 and
the progress target C >= 54; [48,48] is this fold's exact
count, not a bound on any optimum. Checker: interval
certified inside claim (unshare sandbox), exit 3 because
the problem states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#14, #199, #473, #600,
#921, #976); handoff/review bodies were not read or used,
and no upstream code was read or copied.

### semple-steel-threshold-six-states — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/semple-steel-threshold-six-states
- Files: `biology/semple-steel-threshold-six-states/run.py`, `biology/semple-steel-threshold-six-states/claim.json`,
  `biology/semple-steel-threshold-six-states/README.md`, `biology/semple-steel-threshold-six-states/PR-body.md`

Entry 120 is a biology certified computation, not a Lean
proof. It certifies `[4, 4]`: an explicit 19-leaf caterpillar
is defined by 4 six-state characters, optimal for that tree
since 4 = ceil((19-3)/5), verified exactly in `run.py` by
split enumeration (exactly its 16 internal splits are
allowed). Explicitly non-progress: one tree shape at n = 19
does not verify every shape, raise the verified range, or
determine n_6; [4,4] is this tree's minimum defining-set
size, not the brief quantity N. Checker: interval certified
inside claim (unshare sandbox), exit 3 because the problem
states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#50, #117, #486, #525,
#633); handoff/review bodies were not read or used, and no
upstream code was read or copied.

### mackey-glass-decreasing-local-implies-global — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/mackey-glass-decreasing-local-implies-global
- Files: `biology/mackey-glass-decreasing-local-implies-global/run.py`, `biology/mackey-glass-decreasing-local-implies-global/claim.json`,
  `biology/mackey-glass-decreasing-local-implies-global/README.md`, `biology/mackey-glass-decreasing-local-implies-global/PR-body.md`

Entry 121 is a biology certified computation, not a Lean
proof. It certifies `[112/25, 9/2]` for the Hopf branch
coefficient tau2 at tau0 = arccos(-1/10)/sqrt(99), by exact
Lindstedt-Poincare solvability in `run.py` (algebra over
Q(sqrt(99), i), rational bounds on tau0): 4.487 < tau2 <
4.493, so tau2 > 0, the Hopf bifurcation is supercritical,
and no subcritical small periodic branch exists just below
tau0. Explicitly non-progress: this proves global
attractivity for no tau, does not beat the published
tau1 ~ 0.158294, and does not exclude large-amplitude
orbits in [tau1, tau0); the interval encloses tau2, not a
global-attractivity threshold. Checker: interval certified
inside claim (unshare sandbox), exit 3 because the problem
states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 3 open pull requests (#93, #485, #506);
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### nicholson-blowflies-smith-conjecture — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/nicholson-blowflies-smith-conjecture
- Files: `biology/nicholson-blowflies-smith-conjecture/run.py`, `biology/nicholson-blowflies-smith-conjecture/claim.json`,
  `biology/nicholson-blowflies-smith-conjecture/README.md`, `biology/nicholson-blowflies-smith-conjecture/PR-body.md`

Entry 122 is a biology certified computation, not a Lean
proof. It certifies `[89/1000, 9/100]` for the Hopf branch
coefficient tau2 = 1/72 + tau0/16 at c = 2
(tau0 = 2 pi/(3 sqrt(3))), by exact Lindstedt-Poincare
solvability in `run.py` (algebra over Q(sqrt(3), i), pi
bounded by Machin/alternating arctan brackets, sqrt(3) by
squaring): tau2 > 0, the Hopf bifurcation is supercritical,
small periodic orbits branch to tau > tau0, and none
bifurcate into tau < tau0. Explicitly non-progress for
Smith's conjecture: no counterexample orbit at tau < tau_c,
no global attractivity certified anywhere in the
Liz-Tkachenko-Trofimchuk gap, and large-amplitude orbits
are not excluded; the interval encloses tau2, not a
global-attractivity threshold. Checker: interval certified
inside claim (unshare sandbox), exit 3 because the problem
states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#185, #191, #391, #454,
#509); handoff/review bodies were not read or used, and no
upstream code was read or copied.

### wilhelm-heinrich-oscillator-unique-limit-cycle — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle
- Files: `biology/wilhelm-heinrich-oscillator-unique-limit-cycle/run.py`, `biology/wilhelm-heinrich-oscillator-unique-limit-cycle/claim.json`,
  `biology/wilhelm-heinrich-oscillator-unique-limit-cycle/README.md`, `biology/wilhelm-heinrich-oscillator-unique-limit-cycle/PR-body.md`

Entry 123 is a biology certified computation, not a Lean
proof. It certifies `[-1/80, -1/80]` for the Hopf first
Lyapunov coefficient l1 at kappa=(3,1,1,1,1), by exact
Gaussian-rational multilinear-form computation in `run.py`
under the stated normalisation q=(1,-i/2,(1-i)/2), Jq=iq,
<p,q>=1, with transversality Re dlambda/da = 1/10 > 0:
l1 < 0, so the Hopf bifurcation is supercritical, consistent
with the brief. Explicitly non-progress: the brief already
records supercritical Hopf and stable-cycle existence;
uniqueness and the maximum number of periodic orbits remain
open and untouched, and the interval encloses l1 only, not
that maximum. Checker: interval certified inside claim
(unshare sandbox), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#126, #186, #325, #355,
#432, #508); handoff/review bodies were not read or used,
and no upstream code was read or copied.

### chvatal-sankoff-dna-alphabet — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/chvatal-sankoff-dna-alphabet
- Files: `biology/chvatal-sankoff-dna-alphabet/run.py`, `biology/chvatal-sankoff-dna-alphabet/claim.json`,
  `biology/chvatal-sankoff-dna-alphabet/README.md`, `biology/chvatal-sankoff-dna-alphabet/PR-body.md`

Entry 124 is a biology certified computation, not a Lean
proof. It certifies `[589413364681/1099511627776, 773/1000]`
(approx [0.5360683323, 0.773]) for the Chvatal-Sankoff
constant gamma_4 = lim E[LCS(X_n,Y_n)]/n over a uniform
4-letter alphabet: the lower end is E[L_11]/11 by
superadditivity, with E[L_11] computed exactly by
profile-state DP over alphabet-permutation representatives
of X (transition asserted against direct LCS DP, machinery
cross-checked at n = 4 against brute force over all 4^8
pairs); the upper end is the first-moment bound, with
H_2(773/1000) < 773/1000 verified as an exact integer
inequality. Explicitly non-progress: the brief records
claimed bounds 0.625620068 <= gamma_4 <= 0.678862, and this
enclosure improves neither end. Checker: interval certified
inside claim (unshare sandbox), exit 1 because the
machine-readable progress target (lo > 0.625620068 or
hi < 0.678861544257) is not met — the disclosed
non-progress, not a failure of the interval certification.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#234, #401, #412, #431,
#573, #1083) may already certify far stronger bounds;
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### ranked-spr-hspr-diameter — certified exact value (biology)

- Problem page: https://lefttosolve.com/biology/p/ranked-spr-hspr-diameter
- Files: `biology/ranked-spr-hspr-diameter/run.py`, `biology/ranked-spr-hspr-diameter/claim.json`,
  `biology/ranked-spr-hspr-diameter/README.md`, `biology/ranked-spr-hspr-diameter/PR-body.md`

Entry 125 is a biology certified computation, not a Lean
proof. It certifies `[9, 9]`: the HSPR graph on ranked trees
with 8 leaves has diameter Delta(8) = 9 exactly, matching
floor(3(n-2)/2) — one of the brief's certified targets, so
progress against the brief baseline (exact values were known
only for n <= 7). Proof: all 1,587,600 ranked trees enumerated
in parent-rank encoding; eccentricity is invariant under leaf
relabelling, so reachability bitsets from one representative
of each of the 272 shapes are propagated simultaneously over
HSPR adjacency — after 8 steps some vertex is still unreached
(diameter >= 9, explicit pair in the evidence), after 9 steps
every vertex is reached from every representative (diameter
<= 9). Delta(9), the general formula and RSPR remain open;
nothing is claimed beyond n = 8. Checker: interval certified
inside claim (unshare sandbox), exit 3 because the problem
states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 7 open pull requests (#57, #125, #232, #242, #296,
#624, #682) may already certify this or stronger;
handoff/review bodies were not read or used, and no
upstream code was read or copied.

### n-site-phosphorylation-2n-1-steady-states — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/n-site-phosphorylation-2n-1-steady-states
- Files: `biology/n-site-phosphorylation-2n-1-steady-states/run.py`, `biology/n-site-phosphorylation-2n-1-steady-states/claim.json`,
  `biology/n-site-phosphorylation-2n-1-steady-states/README.md`, `biology/n-site-phosphorylation-2n-1-steady-states/PR-body.md`

Entry 126 is a biology certified computation, not a Lean
proof. It certifies `[5, 5]`, explicitly non-progress: an
explicit n=5 sequential distributive phosphorylation instance
(positive rational rate constants, totals E_tot=F_tot=1,
S_tot=60000) with exactly 5 nondegenerate positive steady
states in one compatibility class, proved by exact rational
Sturm root isolation of the degree-12 univariate polynomial
from the standard parametrization plus a squarefreeness check.
5 = 2*floor(5/2)+1 is already established for n=5; progress
requires >= 8, target 9. Checker: interval certified inside
claim (unshare sandbox), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 8 open pull requests (#65, #72, #94, #101, #255,
#495, #514, #586) may already certify more; handoff/review
bodies were not read or used, and no upstream code was read
or copied.

### hexagonal-grid-firefighter-one-per-turn — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn
- Files: `biology/hexagonal-grid-firefighter-one-per-turn/run.py`, `biology/hexagonal-grid-firefighter-one-per-turn/claim.json`,
  `biology/hexagonal-grid-firefighter-one-per-turn/README.md`, `biology/hexagonal-grid-firefighter-one-per-turn/PR-body.md`

Entry 127 is a biology certified computation, not a Lean
proof. It certifies `[8, 8]`, explicitly non-progress and
restricted: exhaustive breadth-first enumeration of all
boundary-protection strategies (protect a boundary vertex
every turn) on the honeycomb graph to depth 7, canonicalised
under the 6 origin-fixing automorphisms (192925 canonical
states at depth 7, cross-checked against a no-symmetry
enumeration to depth 5), shows the minimum boundary size
after 7 turns is exactly 10, so no boundary-protection
strategy contains the infection within 8 turns. Strategies
protecting non-boundary vertices are not ruled out, the
1-containability question is not decided, and the brief's
partial progress (all-strategy Lean non-containment within
T turns, or beating the 2/3 surviving rate) is not achieved.
Checker: run.py re-ran in sandbox and its interval [8, 8]
was certified inside the claim (exact rational comparison),
exit 0; the evidence format check rejects this contribution
because the problem is Lean-contract (it expects a
Statements/ or proofs/ Lean file), and no Lean statement or
proof is claimed.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 4 open pull requests (#35, #81, #249, #346) may
already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read
or copied.

### perfect-phylogeny-local-obstructions-four-states — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/perfect-phylogeny-local-obstructions-four-states
- Files: `biology/perfect-phylogeny-local-obstructions-four-states/run.py`, `biology/perfect-phylogeny-local-obstructions-four-states/claim.json`,
  `biology/perfect-phylogeny-local-obstructions-four-states/README.md`, `biology/perfect-phylogeny-local-obstructions-four-states/PR-body.md`

Entry 128 is a biology certified computation, not a Lean
proof. It certifies `[5, 5]`, explicitly non-progress: an
explicit minimally incompatible set of 5 four-state
characters on 5 taxa (11222 / 21133 / 32114 / 43311 /
14441). The state-1 classes form an induced C5 in the
partition-intersection graph (consecutive classes meet,
non-consecutive are disjoint), so the five characters are
incompatible by the Buneman/Steel chordal characterization;
for each character omitted, an explicit perfect phylogeny
for the remaining four is embedded in run.py and verified
exactly (tree, taxa present, every state class connected),
so every proper subset is compatible by heredity. Hence
k = 5 is attained and f(4) >= 5 if it exists, equalling the
brief's known lower bound / current best; progress needs
k >= 6, which a bounded search did not find. Checker:
evidence check OK; run.py re-ran in sandbox and its
interval [5, 5] was certified inside the claim (exact
rational comparison), exit 3 because the problem states no
machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#113, #228, #306, #312,
#317, #336, #364, #539, #551, #631) may already certify
this or stronger; handoff/review bodies were not read or
used, and no upstream code was read or copied.

### dna-codes-constant-gc-content — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/dna-codes-constant-gc-content
- Files: `biology/dna-codes-constant-gc-content/run.py`, `biology/dna-codes-constant-gc-content/claim.json`,
  `biology/dna-codes-constant-gc-content/README.md`, `biology/dna-codes-constant-gc-content/PR-body.md`

Entry 129 is a biology certified computation, not a Lean
proof. It certifies `[198, 198]`, explicitly non-progress: an
explicit constant-GC code for the cell (n, d, w) = (8, 4, 4)
with 198 words over {A, C, G, T}, each length 8 with exactly
4 letters in {C, G}, pairwise Hamming distance at least 4
(minimum exactly 4), so A_4^GC(8, 4, 4) >= 198. run.py
embeds the word list and verifies length, alphabet, GC
count, no duplicates, and all 19503 pairwise distances
exactly. The brief's current best for this cell is 272
(progress needs >= 273; primary cell (10, 6, 5) needs
>= 153 vs record 152), so this settles nothing and
[198, 198] is the exact size of this code, not a value of
A_4^GC(8, 4, 4). Found by iterated local search ((1,2)-swap
plateau search with tabu and perturbation) on the conflict
graph of all 17920 constant-GC words; heuristic only.
Checker: evidence check OK; run.py re-ran in sandbox and
its interval [198, 198] was certified inside the claim
(exact rational comparison), exit 3 because the problem
states no machine-readable target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#60, #98, #302, #371,
#396, #421, #443, #455, #480, #552) may already certify
this or stronger; handoff/review bodies were not read or
used, and no upstream code was read or copied.

### bd-reducers-of-fixation-exist — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/bd-reducers-of-fixation-exist
- Files: `biology/bd-reducers-of-fixation-exist/run.py`, `biology/bd-reducers-of-fixation-exist/claim.json`,
  `biology/bd-reducers-of-fixation-exist/README.md`, `biology/bd-reducers-of-fixation-exist/PR-body.md`

Entry 130 is a biology certified computation, not a Lean
proof. It certifies `[8, 8]`, explicitly non-progress: an
exhaustive certificate that no connected unweighted graph
on N <= 8 vertices is a Bd reducer of fixation. [8, 8] is
the exhaustive bound attained; partial progress is counted
only from N0 >= 10, and existence for weighted graphs or
N >= 9 remains open (one vertex beyond the brief's curator
float scan over N <= 7). run.py embeds adjacency bitmasks
for all 12111 connected unlabelled graphs on 3--8 vertices
and verifies counts, distinctness, connectedness and
canonical-representative status, so the list is exhaustive
rather than trusted. Regular graphs (31) have Phi_G = Phi_0
exactly; every non-regular graph has exact rational
Phi_G'(1) != (N-1)/(2N) via the weak-selection formula with
ancestral pair-coalescence times solved by Bareiss
fraction-free elimination (734 derivative below, 11346
above; no floating point). Checker: evidence check OK;
run.py re-ran in sandbox (130 s) and its interval [8, 8]
was certified inside the claim (exact rational comparison),
exit 3 because the problem states no machine-readable
target.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#17, #164, #188, #224,
#284, #288, #315, #359, #363, #536) may already certify
this or stronger; handoff/review bodies were not read or
used, and no upstream code was read or copied.

### klarner-constant-lattice-animals — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/klarner-constant-lattice-animals
- Files: `biology/klarner-constant-lattice-animals/run.py`, `biology/klarner-constant-lattice-animals/claim.json`,
  `biology/klarner-constant-lattice-animals/README.md`, `biology/klarner-constant-lattice-animals/PR-body.md`

Entry 131 is a biology certified computation, not a Lean
proof. It certifies `[167/50, 22619/5000]` = [3.34, 4.5238]
for the Klarner constant lambda, explicitly non-progress:
the brief's known bounds are 4.00253 <= lambda <= 4.5238,
so the lower bound computed here (3.34) is weaker than the
known 4.00253 and the upper endpoint is cited from the
brief (Bui 2026), not computed; neither bound is improved.
The lower bound uses a width-7 strip transfer matrix
(states are mask plus connectivity partition of the current
column; 4139 states, 169115 transitions, transitions that
permanently close a component forbidden). With z = 50/167,
run.py finds a positive integer vector by floating-point
power iteration and verifies in exact integer arithmetic
that the weighted transition inequality holds for every
state (minimum ratio about 1.0019); the float computation
is only a search device and the certificate is the exact
integer check. The DP is validated in run.py against
brute-force enumeration in 3x4 and 4x3 strips. Checker:
evidence check OK; run.py re-ran in sandbox (7 s) and its
interval [167/50, 22619/5000] was certified inside the
claim (exact rational comparison), exit 1 because the
machine-readable target was not established (3.34 does not
beat 4.00253 and the upper endpoint equals the known
4.5238).

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 8 open pull requests (#70, #165, #206, #238,
#397, #416, #503, #1081) may already certify far stronger
bounds; handoff/review bodies were not read or used, and
no upstream code was read or copied.

### contact-process-z2-critical-rate-lower-bound — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/contact-process-z2-critical-rate-lower-bound
- Files: `biology/contact-process-z2-critical-rate-lower-bound/run.py`, `biology/contact-process-z2-critical-rate-lower-bound/claim.json`,
  `biology/contact-process-z2-critical-rate-lower-bound/README.md`, `biology/contact-process-z2-critical-rate-lower-bound/PR-body.md`

Entry 132 is a biology certified computation, not a Lean
proof. It certifies `[9/25, 971/500]` = [0.36, 1.942]
enclosing lambda_c(Z^2) for the contact process,
explicitly non-progress: the brief's record lower bound
is 0.362 (Cho 2025) and progress requires lambda* > 0.362,
so the lower bound computed here (0.36) is weaker and
the upper endpoint 1.942 is cited from the brief's 1D
bound via line restriction, not computed; no bound is
improved. The lower bound is an exact rational dual
certificate (143 multipliers, denominator 10^7) on the
radius-2 diamond window (13 sites, inner plus shape):
stationarity terms for monomials on the inner sites plus
translation-invariance moment differences, verified
pointwise F(xi_W) >= xi_centre over all 2^13
configurations in exact rational arithmetic in run.py,
so every translation-invariant invariant measure at
lambda = 9/25 has density 0. Checker: evidence check OK;
run.py re-ran in sandbox (27 s) and its interval
[9/25, 971/500] was certified inside the claim (exact
rational comparison), exit 1 because the machine-readable
target was not established (0.36 does not beat 0.362).

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 9 open pull requests (#74, #198, #328, #406,
#408, #415, #507, #1070, #1093) may already certify this
or stronger; handoff/review bodies were not read or
used, and no upstream code was read or copied. Listing
the checker clone's evidence folder for this problem
showed two existing contributor folder names; they were
not opened or used.

### sairs-global-stability-conjecture — certified box (biology)

- Problem page: https://lefttosolve.com/biology/p/sairs-global-stability-conjecture
- Files: `biology/sairs-global-stability-conjecture/run.py`, `biology/sairs-global-stability-conjecture/claim.json`,
  `biology/sairs-global-stability-conjecture/README.md`, `biology/sairs-global-stability-conjecture/PR-body.md`

Entry 133 is a biology certified computation, not a Lean
proof. It certifies global stability of the endemic
equilibrium on one explicit tiny positive-volume parameter
box inside beta_A >= delta_I, R0 > 1 (mu 9+-1/100,
nu 1+-1/100, gamma 90+-1/10, alpha 1+-1/100,
delta_A 1+-1/100, delta_I 1+-1/100, beta_A 12+-1/100,
beta_I 1+-1/100; R0 > 1.082 uniformly), by a
Li-Muldowney Bendixson certificate with P = I:
mu_inf(J^[2]) <= -6 on the whole simplex uniformly on
the box (exact polynomial row-sum identities and rational
bounds in run.py), plus an explicit compact absorbing
set in the interior {S>=2/5, A>=1/20000, I>=1/500000,
R>=1/300} via persistence/barrier estimates, all
inequalities verified exactly. The claim interval
`[1/3906250000000, 1/3906250000000]` is the exact box
volume, not a threshold bound. Not claimed as new
progress: tiny easy-regime box (large mu, gamma), far
from the hard part of Conjecture 15, which remains open
in general. Checker: evidence check OK; run.py re-ran
in sandbox and its interval was certified inside the
claim (exact rational comparison), exit 3 because the
problem states no machine-readable target, so a
maintainer decides whether the claim answers it.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 9 open pull requests (#33, #200, #201, #218,
#389, #515, #769, #813, #989) may already certify this
or larger regions; handoff/review bodies were not read
or used, and no upstream code was read or copied. A
truncated team-note fragment (candidate branch/file
names only) was inadvertently seen in a filtered beat
response; it was not read further or used.

### nk-model-uniform-local-maxima-growth-constant — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/nk-model-uniform-local-maxima-growth-constant
- Files: `biology/nk-model-uniform-local-maxima-growth-constant/run.py`, `biology/nk-model-uniform-local-maxima-growth-constant/claim.json`,
  `biology/nk-model-uniform-local-maxima-growth-constant/README.md`, `biology/nk-model-uniform-local-maxima-growth-constant/PR-body.md`

Entry 134 is a biology certified computation, not a Lean
proof. It certifies an enclosure
`0.571667752 <= lambda_1 <= 0.571667755` (width `3e-9`)
for the uniform K=1 NK constant lambda_1 only, the
brief's warm-up quantity: exact rational Rayleigh quotient
0.5716677529049894... for an explicit degree-8 polynomial
h (lower bound), and Collatz-Wielandt HI*h - Th > 0 on
[0,1] verified by exact Bernstein coefficients with
adaptive subdivision (upper bound), Th computed as an
exact polynomial and checked against direct piecewise
integration. Claim interval
`[571667752/1000000000, 571667755/1000000000]`.
Not claimed as new progress: width 3e-9 does not meet
the brief's 1e-12 warm-up target, and the main K=2
uniform / Gaussian K=1 targets are untouched. Checker:
evidence check OK; run.py re-ran in sandbox and its
interval was certified inside the claim (exact rational
comparison), exit 3 because the problem states no
machine-readable target, so a maintainer decides whether
the claim answers it.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#22, #29, #127, #178,
#216, #226, #276, #341, #356, #422) may already certify
this or tighter enclosures; handoff/review bodies were
not read or used, and no upstream code was read or copied.

### eden-fpp-time-constant-z2 — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/eden-fpp-time-constant-z2
- Files: `biology/eden-fpp-time-constant-z2/run.py`, `biology/eden-fpp-time-constant-z2/claim.json`,
  `biology/eden-fpp-time-constant-z2/README.md`, `biology/eden-fpp-time-constant-z2/PR-body.md`

Entry 135 is a biology certified computation, not a Lean
proof. It certifies `[3/10, 637/1000]` enclosing the
exponential-FPP time constant mu on Z^2, explicitly
non-progress: the upper bound 0.637 does not beat the
record 0.503, and the lower endpoint 3/10 is the brief's
cited record (Alm & Parviainen 2002), not reproved. The
upper bound uses a width-1 strip (rows -1,0,1), block
length 7; block concatenation gives mu <= E[T_block]/7,
and E[T_block] <= 4.457940 is certified by an exact
integer Bellman supersolution over all 180,999 reachable
infected sets of the 24-vertex rectangle (float DP only
proposes the candidate; every inequality is re-verified
in exact integer arithmetic, worst slack 4 in units of
1e-6). Checker: evidence check OK; run.py re-ran in
sandbox (11 s) and its interval [3/10, 637/1000] was
certified inside the claim (exact rational comparison),
exit 1 because the machine-readable target was not
established (0.637 does not beat 0.503 and the lower
endpoint equals the record).

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#195, #203, #208, #241,
#279, #285, #327, #331, #334, #345) may already certify
far stronger bounds; handoff/review bodies were not read
or used, and no upstream code was read or copied.

### random-rna-max-base-pairs-constant — certified enclosure (biology)

- Problem page: https://lefttosolve.com/biology/p/random-rna-max-base-pairs-constant
- Files: `biology/random-rna-max-base-pairs-constant/run.py`, `biology/random-rna-max-base-pairs-constant/claim.json`,
  `biology/random-rna-max-base-pairs-constant/README.md`, `biology/random-rna-max-base-pairs-constant/PR-body.md`

Entry 136 is a biology certified computation, not a Lean
proof. It certifies `[1032651433/4026531840, 1/2]`
(0.2564617576... <= beta <= 1/2) for the Nussinov constant
beta = lim E[N(X_n)]/n (min hairpin 3, pairs AU/GC/GU,
uniform letters), explicitly non-progress: 0.25646 does
not beat the target lower bound 0.30 and 1/2 does not beat
0.49. Lower bound: superadditivity gives
beta >= E[N(X_15)]/15, and run.py computes
sum_x N(x) = 4130605732 over all 4^15 strings exactly by
a bitset DP over all strings simultaneously; the same code
at length 11 reproduces the brief's exact enumeration sum
10143452 as a sanity check. Upper bound 1/2 is the trivial
disjoint-pairs bound, not improved. The lower endpoint
exceeds the brief's length-11 value 0.21985 only because
the block is longer. Checker: evidence check OK; run.py
re-ran in sandbox (40 s) and its interval
[1032651433/4026531840, 1/2] was certified inside the
claim (exact rational comparison), exit 1 because the
machine-readable target was not established.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#196, #197, #215, #236,
#243, #303, #332, #333, #352, #444) may already certify
far stronger bounds; handoff/review bodies were not read
or used, and no upstream code was read or copied.

### nimfa-sis-decay-complete-graph-bound — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/nimfa-sis-decay-complete-graph-bound
- Files: `biology/nimfa-sis-decay-complete-graph-bound/NimfaRegular.lean`,
  `biology/nimfa-sis-decay-complete-graph-bound/README.md`, `biology/nimfa-sis-decay-complete-graph-bound/PR-body.md`

Entry 137 is a Lean proof of an exact subcase, explicitly
non-progress against the general NIMFA SIS decay conjecture
(y(t) <= 1/(1+t) at threshold tau = 1/lambda_1(A) for all
graphs, equality on K_N). It proves sorry-free: for any
adjacency matrix with all row sums d and rate tau with
tau * d = 1, the uniform vector v_i(t) = 1/(1+t) satisfies
the NIMFA ODE exactly with v_i(0) = 1; its average is
exactly 1/(1+t), so the conjectured bound is attained with
equality on regular graphs (in particular K_N); and a scalar
comparison lemma (y > 0, y(0) = 1, y'(s) <= -(y s)^2 on
[0,t] implies y(t) <= 1/(1+t)). Not claimed: the general
conjecture, lambda_1(A) = d (hypothesis stated as tau*d = 1),
ODE uniqueness, or the pointwise differential inequality for
general graphs. Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all three theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#19, #76, #248, #254, #832)
may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.

### prion-general-incidence-global-stability — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/prion-general-incidence-global-stability
- Files: `biology/prion-general-incidence-global-stability/PrionEquilibrium.lean`,
  `biology/prion-general-incidence-global-stability/README.md`, `biology/prion-general-incidence-global-stability/PR-body.md`

Entry 138 is a Lean proof of an exact subcase, explicitly
non-progress against the prion global-stability problem
(endemic equilibrium GAS also when p < 1 or delta < mu, or a
periodic orbit). It proves sorry-free: any equilibrium with
V, W, Q > 0 (lambda, delta, tau, mu, gamma > 0, omega,
M_p >= 0, k, p free) has W = 1,
V = (mu + lambda omega M_p)/(tau + delta omega M_p),
Q = (R0 - 1)/(tau/delta + omega M_p) with
R0 = lambda tau/(delta mu), and forces R0 > 1, so the
positive equilibrium is unique when it exists and none exists
for R0 <= 1; conversely R0 > 1 gives V, Q > 0 and (V, 1, Q)
an equilibrium. Not claimed: global or local asymptotic
stability in any parameter region, any periodic orbit, the
ODE flow, or anything about the p-dependence of stability
(equilibrium algebra is k,p-independent since W = 1).
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for both theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#32, #78, #221, #245, #453)
may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.

### household-herd-immunity-hd-exceeds-hc — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/household-herd-immunity-hd-exceeds-hc
- Files: `biology/household-herd-immunity-hd-exceeds-hc/HouseholdMu4.lean`,
  `biology/household-herd-immunity-hd-exceeds-hc/README.md`, `biology/household-herd-immunity-hd-exceeds-hc/PR-body.md`

Entry 139 is a Lean proof of an exact subcase, explicitly
non-progress against Conjecture 4.12 (hD > hC for every
n >= 4; first target n = 4, T_I ~ Exp(1)). It proves
sorry-free, for phi = 1/(1+theta) and L = lambda_L > 0, from
the brief's beta equations: beta1 = 1, beta2 = 2L/(1+L),
beta3 = 3L^2(2L+3)/((1+L)^2(2L+1)); exact rational mu2, mu3
and mu4 = (48L^6+196L^5+310L^4+217L^3+73L^2+13L+1)/
((1+L)^3(2L+1)^2(3L+1)); 1 < mu4(L) < 4 for L > 0; and
lambda_G < R_* = mu4(L) lambda_G < 4 lambda_G (E[T_I] = 1).
Not claimed: hD > hC for n = 4 or any n, any definition or
comparison of hC and hD, the transcendental final-size
equation, or constant/general infectious periods.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all four theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 4 open pull requests (#67, #89, #187, #554) may
already certify this or stronger; handoff/review bodies were
not read or used, and no upstream code was read or copied.

### multitype-final-size-detailed-balance-k3 — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/multitype-final-size-detailed-balance-k3
- Files: `biology/multitype-final-size-detailed-balance-k3/MultitypeFinalSize.lean`,
  `biology/multitype-final-size-detailed-balance-k3/README.md`, `biology/multitype-final-size-detailed-balance-k3/PR-body.md`

Entry 140 is a Lean proof of an exact subcase, explicitly
non-progress against Bizzotto-Ball-Britton Conjecture 3.1
for k = 3, |A| = 3. In the symmetric formulation
S_ij = pi_i m_ij it proves sorry-free: the exponential
final-size equation implies its logarithmic form
pi_j (-log (1-tau_j)) = sum_i S_ij tau_i; the weighted
identity sum_j pi_j (-log (1-tau_j)) = sum_i pi_i r_i tau_i
for every final-size solution; constant row-sum rate r with
uniform tau, 1-tau = exp(-r tau), solves the final-size
equations for every symmetric S with those row sums;
stationarity algebra 1/(1-tau) - r = c iff
tau = 1 - 1/(c+r), with c, r > 0 and tau > 0 forcing
tau < 1 and c + r > 1; stationarity at all types gives
overall attack fraction 1 - sum_i pi_i/(c+r_i) and the
exact constraint sum_i pi_i log(c+r_i) =
sum_i pi_i r_i (1 - 1/(c+r_i)) on c. Not claimed:
Conjecture 3.1 for k = 3 or any k, maximiser existence,
interiority or stationarity, the Theorem 3.5 bound, or
existence/maximality/uniqueness of final-size solutions.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all seven theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#49, #82, #111, #250, #534)
may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.

### smoluchowski-self-similar-uniqueness — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/smoluchowski-self-similar-uniqueness
- Files: `biology/smoluchowski-self-similar-uniqueness/SmoluchowskiKernel.lean`,
  `biology/smoluchowski-self-similar-uniqueness/README.md`, `biology/smoluchowski-self-similar-uniqueness/PR-body.md`

Entry 141 is a Lean proof of an exact subcase, explicitly
non-progress against uniqueness of the mass-conserving
self-similar profile for K(x,y) = x^α y^β + x^β y^α
(concrete target K = √(x/y) + √(y/x)). It proves sorry-free:
the general kernel (real powers) is symmetric, positive for
x, y > 0, and homogeneous of degree α + β; the target kernel
is symmetric, equals 2 on the diagonal, is scale-invariant,
and satisfies 2 ≤ √(x/y) + √(y/x) for x, y > 0 with equality
iff x = y; and finite weak-form moment identities for a
symmetric discrete kernel — symmetry collapses the two loss
terms, mass conservation (φ = id produces 0), and
particle-number decay (φ = 1 produces -∑∑ κ_ij f_i f_j).
Not claimed: existence, uniqueness or local uniqueness of
self-similar profiles for any kernel, the profile integral
equation, or any continuum moment identity (finite sums only).
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all eleven theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 5 open pull requests (#42, #90, #428, #452, #929)
may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.

### glucose-insulin-sdm-global-stability — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/glucose-insulin-sdm-global-stability
- Files: `biology/glucose-insulin-sdm-global-stability/GlucoseInsulinEquilibrium.lean`,
  `biology/glucose-insulin-sdm-global-stability/README.md`, `biology/glucose-insulin-sdm-global-stability/PR-body.md`

Entry 142 is a Lean proof of an exact subcase, explicitly
non-progress against global asymptotic stability of the positive
equilibrium of the glucose-insulin single-delay model at the
fitted parameters of subjects 7 and 27. It proves sorry-free
(all parameters positive, γ > 0): the Hill function
f(x) = x^γ/(α^γ + x^γ) satisfies 0 < f x < 1 for x > 0,
f α = 1/2, 1 - f x = 1/(1 + (x/α)^γ), is strictly increasing
on positive inputs, and is differentiable at x > 0 with
f' x = γ f x (1 - f x)/x; there is a unique positive equilibrium
(G, I) with b = eG + aGI and cI = d f G (existence by IVT),
with bounds b/(e + ad/c) < G < b/e and I < d/c; and the
loop-gain identity a G d f' G = γ a c I (1 - f G) at equilibrium,
so the Palumbo–Panunzi–De Gaetano condition γ a I (1 - f G) ≤ e + aI
is equivalent to a G d f' G ≤ c (e + aI). Not claimed: GAS or
local stability for any delay or parameters (including subjects
7 and 27), characteristic equation or Hopf analysis, periodic
orbits, or any fitted-parameter numerics.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all eleven theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 6 open pull requests (#40, #80, #120, #446, #535, #585)
may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.

### ross-macdonald-waning-immunity-global-stability — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/ross-macdonald-waning-immunity-global-stability
- Files: `biology/ross-macdonald-waning-immunity-global-stability/RossMacdonaldEquilibrium.lean`,
  `biology/ross-macdonald-waning-immunity-global-stability/README.md`, `biology/ross-macdonald-waning-immunity-global-stability/PR-body.md`

Entry 143 is a Lean proof of an exact subcase, explicitly
non-progress against global asymptotic stability of the endemic
equilibrium for the Ross–Macdonald SIRS–SI model with waning
immunity r₂ > 0. It proves sorry-free (all parameters positive,
δ ≥ 0): the disease-free equilibrium
(Λ_h/μ_h, 0, 0, Λ_v/μ_v, 0); any equilibrium with I_h, I_v > 0 has
explicit components, with I_h = Λ_h(1 - 1/R₀²)/K,
R₀² = β_vβ_hΛ_hΛ_v/(μ_hμ_v²(μ_h + δ + r₁)) and
K = μ_h + δ + r₁μ_h/(r₂ + μ_h) + (μ_h + δ + r₁)μ_hμ_v/(β_vΛ_v) > 0,
forcing R₀² > 1, so the positive equilibrium is unique; conversely
R₀² > 1 gives a positive equilibrium, and none exists for
R₀² ≤ 1. Not claimed: GAS or local stability for any parameters
(including δ = 0), periodic orbits, ODE flow, or Routh–Hurwitz.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all four theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 7 open pull requests (#38, #79, #214, #220, #251, #553,
#697) may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.
Disclosure: starting the beat process exposed the full lease in a
local tool-error message; it was not sent anywhere except the desk
beat call itself.

### random-edge-auso-semismooth-fitness-landscape — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/random-edge-auso-semismooth-fitness-landscape
- Files: `biology/random-edge-auso-semismooth-fitness-landscape/RandomEdgePotential.lean`,
  `biology/random-edge-auso-semismooth-fitness-landscape/README.md`, `biology/random-edge-auso-semismooth-fitness-landscape/PR-body.md`

Entry 144 is a Lean proof of an exact subcase, explicitly
non-progress against improving 2^{Ω(√(n log n))} ≤ E(n) ≤ O(1.8^n)
for the maximum expected Random-Edge walk length on an AUSO /
semismooth landscape of the n-cube, and does not decide whether
E(n) = 2^{o(n)}. It proves sorry-free: the expected-remaining-steps
potential expSteps, defined by well-founded recursion on a height
function strictly decreasing along out-edges, is 0 at sinks and
1 plus the out-neighbour average elsewhere, satisfies
0 ≤ expSteps v ≤ h v (so a height bound h v ≤ N bounds the
expectation by N — for the cube only the trivial path-length
bound, weaker than the known O(1.8^n)), and is the unique function
satisfying that harmonic equation; and on the exact linear
landscape on {0,1}^n (flip one 0 to 1) the expected length from v
is exactly the number of 0 coordinates, at most n from any start
and exactly n at the all-0 vertex, so the maximum over starts for
that landscape is exactly n. Not claimed: any improvement of
either E(n) bound, E(n) = 2^{o(n)} either way, or any
AUSO/semismooth-specific structure beyond acyclicity via height.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all thirteen theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 7 open pull requests (#12, #91, #261, #441, #447, #690,
#1067) may already certify this or stronger; handoff/review bodies
were not read or used, and no upstream code was read or copied.
Disclosure: starting the beat process exposed the full lease in a
local tool-error message; it was not sent anywhere except the desk
beat call itself.

### persistent-phylogeny-1-dollo-complexity — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/persistent-phylogeny-1-dollo-complexity
- Files: `biology/persistent-phylogeny-1-dollo-complexity/PersistentPhylogeny.lean`,
  `biology/persistent-phylogeny-1-dollo-complexity/README.md`, `biology/persistent-phylogeny-1-dollo-complexity/PR-body.md`

Entry 145 is a Lean proof of exact subcases, explicitly
non-progress against whether the 1-Dollo (persistent perfect
phylogeny) decision problem is in P or NP-complete; no algorithm
or hardness result is claimed. In the jointly-laminar gain/loss
model (supports S = G \ L) it proves sorry-free: every matrix
with at most two characters is realisable, so no obstruction
involves only two characters; zero-loss (perfect phylogeny)
realisability is exactly laminarity of the supports; closure
under subfamily restriction, row relabelling, and adjoining a
constant character; supports univ \ {c} are realisable with one
loss each but not laminar for three characters, so one loss
genuinely adds power; and boundary characters force gain/loss in
any realisation. The tree-to-laminar converse is not formalised.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all twelve theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 8 open pull requests (#69, #311, #340, #436, #481,
#537, #566, #588) may already certify this or stronger;
handoff/review bodies were not read or used, and no upstream
code was read or copied. Disclosure: starting the beat process
exposed the full lease in a local tool-error message; it was not
sent anywhere except the desk beat call itself.

### oncolytic-virotherapy-abernathy-conjecture — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/oncolytic-virotherapy-abernathy-conjecture
- Files: `biology/oncolytic-virotherapy-abernathy-conjecture/OncolyticEquilibrium.lean`,
  `biology/oncolytic-virotherapy-abernathy-conjecture/README.md`, `biology/oncolytic-virotherapy-abernathy-conjecture/PR-body.md`

Entry 146 is a Lean proof of an exact subcase, explicitly
non-progress against the Abernathy–Abernathy–Stevens conjecture
(GAS of the positive equilibrium for N₀ < N < δ_V, attracting
periodic orbit for 0 < N < N₀, at fitted parameters). For general
positive parameters γ, δ_I, c, δ_E, α, δ_V > 0 and N > 0 it
proves sorry-free: the cure state (0, 0, 0, N/δ_V) is always an
equilibrium; every nonnegative equilibrium is either the cure
state or strictly positive in all components, and the latter
forces N < δ_V; if 0 < N < δ_V a strictly positive equilibrium
exists (IVT on the concave scalar quadratic from eliminating
U, E, V in favour of I); that positive equilibrium is unique;
and if N ≥ δ_V there is no strictly positive equilibrium. Not
claimed: GAS or local stability for any N (including fitted
values or an explicit rational N), periodic orbits,
Hopf/Routh–Hurwitz analysis, the characteristic polynomial, or
N₀; the paper already states this equilibrium picture.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all seven theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 9 open pull requests (#10, #212, #219, #353, #497,
#556, #557, #570, #589) may already certify this or stronger;
handoff/review bodies were not read or used, and no upstream
code was read or copied.

### group-testing-hu-hwang-wang-cutoff — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/group-testing-hu-hwang-wang-cutoff
- Files: `biology/group-testing-hu-hwang-wang-cutoff/GroupTestingCounting.lean`,
  `biology/group-testing-hu-hwang-wang-cutoff/README.md`, `biology/group-testing-hu-hwang-wang-cutoff/PR-body.md`

Entry 147 is a Lean proof of exact subcases, explicitly
non-progress against the Hu–Hwang–Wang cutoff conjecture
M(d, n) = n - 1 for n ≤ 3d: no new constant c > 21/8, none of
the listed warm-up cases (2,6), (3,8), (3,9), (4,11), (4,12)
settled, and no refutation. In an explicit decision-tree model
of adaptive algorithms it proves sorry-free: a correct tree of
depth t for d defectives among n items satisfies C(n, d) ≤ 2^t;
if 2^(n-2) < C(n, d) every correct tree has depth at least
n - 1, giving depth ≥ n - 1 for (d, n) = (1,3), (2,4), (2,5),
(3,6), (3,7), (4,8), all with n ≤ 3d (with the brief's
M(d, n) ≤ n - 1, not formalised here in general, these have
M(d, n) = n - 1); (d, n) = (2, 4) is exact in the tree model
outright, with an explicit depth-3 individual-testing tree; and
counting alone cannot settle (2, 6), since C(6, 2) = 15 ≤ 16.
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only; counting-insufficiency [propext] only).

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#55, #68, #77, #92, #163, #202,
#277, #370, #517, #555) may already certify this or stronger;
handoff/review bodies were not read or used, and no upstream
code was read or copied.

### luria-delbruck-dsd-threshold — Lean exact subcase (biology)

- Problem page: https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold
- Files: `biology/luria-delbruck-dsd-threshold/LuriaDelbruckPsi.lean`,
  `biology/luria-delbruck-dsd-threshold/README.md`, `biology/luria-delbruck-dsd-threshold/PR-body.md`

Entry 148 is a Lean proof of elementary exact facts, explicitly
non-progress against the Luria–Delbrück DSD threshold problem:
uniqueness of any γ_i, strict decrease of γ_i to 0, unimodality,
and the γ > γ_0 warm-up / DSD conclusion are not claimed, and
γ_0 is not located beyond a crossing in (0, 1). For
ψ_γ(x) = x * (x^(-γ) - (x+1)^(-γ)) with real powers it proves
sorry-free: positivity for γ > 0, x > 0; ψ_0 = 0, exponential
form, and continuity in γ; derivative in γ at 0 equal to
x * (log (x+1) - log x); ψ_1(x) = 1/(x+1); ψ_γ(1) = 1 - 2^(-γ),
strictly increasing in γ; ψ_γ(x) < x^(1-γ); ψ_γ(x) < 1 for
γ ≥ 1, x ≥ 1; and existence of a crossing γ ∈ (0, 1) with
ψ_γ(1) = ψ_γ(2), by a derivative sign at 0, sign change by
γ = 1, and the intermediate value theorem (existence only).
Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no sorry/admit/native_decide,
`#print axioms` = [propext, Classical.choice, Quot.sound]
(standard only) for all eleven theorems.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Duplicate-
disclosed: 10 open pull requests (#4, #367, #392, #435, #493,
#533, #538, #692, #730, #1057) may already certify this or
stronger; handoff/review bodies were not read or used, and no
upstream code was read or copied. Disclosure: desk
metadata/hint text (including a Builds-on suggestion) was
printed by a metadata extraction step and not used; the full
lease appeared in a local tool-error message only and was not
sent anywhere except the desk beat call.

### lennard-jones-eight-atom-cluster-minimum — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/lennard-jones-eight-atom-cluster-minimum
- Files: `physics/lennard-jones-eight-atom-cluster-minimum/run.py`,
  `physics/lennard-jones-eight-atom-cluster-minimum/claim.json`,
  `physics/lennard-jones-eight-atom-cluster-minimum/README.md`,
  `physics/lennard-jones-eight-atom-cluster-minimum/PR-body.md`

Entry 149 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`-28 <= E_8^* <= -19.821489` for the global minimum energy
of the 8-atom Lennard-Jones cluster (reduced units): each
of the 28 pair terms `4(t^2-t)`, `t = r^(-6) > 0`, satisfies
`4(t^2-t) >= -1`, giving `E_8^* >= -28`; the upper end is
the exactly enclosed (rational-coordinate, Fraction
arithmetic) energy of an explicit configuration found by
numerical optimisation in scratch, coordinates rounded to
6 decimal places. Checked locally: `run.py` prints
`{"interval": ["-28", "-19821489/1000000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — the brief's progress bar is a
certified lower end above `-19.8215`, the pair bound `-28`
is far below it, and the upper end merely reproduces the
putative minimum `-19.821489`; global optimality is not
claimed. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied. A
beat response head exposed a note id/handle fragment,
unused.

### ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet
- Files: `physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/run.py`,
  `physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/claim.json`,
  `physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/README.md`,
  `physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/PR-body.md`

Entry 150 is a physics certified computation, not a Lean
proof. It certifies the enclosure `-3/4 <= e0 <= -3/8` for
the thermodynamic-limit ground-state energy per site of the
spin-1/2 triangular Heisenberg antiferromagnet, J = 1: the
upward elementary triangles partition the bond set and each
triangle operator is at least `-3/4` (exact rational matrix
identity and LDL^T PSD check), and the 120-degree
three-sublattice product state has energy per site exactly
`-3/8`. Checked locally: `run.py` prints
`{"interval": ["-3/4", "-3/8"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — far weaker at both ends than the
brief's known bounds `-0.64135 <= e0 <= -0.51804` and its
progress bars (lower end at least `-0.60` or upper end at
most `-0.53`). Crowding is unverified (desk metadata for
physics carries no open-PR count). Handoff/review bodies
were not read or used, and no upstream code was read or
copied.

### square-lattice-heisenberg-ground-state-energy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy
- Files: `physics/square-lattice-heisenberg-ground-state-energy/run.py`,
  `physics/square-lattice-heisenberg-ground-state-energy/claim.json`,
  `physics/square-lattice-heisenberg-ground-state-energy/README.md`,
  `physics/square-lattice-heisenberg-ground-state-energy/PR-body.md`

Entry 151 is a physics certified computation, not a Lean
proof. It certifies the enclosure `-3/4 <= epsilon_0 <= -13/24`
for the thermodynamic-limit ground-state energy per site of
the spin-1/2 square-lattice Heisenberg antiferromagnet,
J = 1: the lower end is Anderson's star bound (each five-spin
star operator at least `-3/2`, exact rational LDL^T PSD check,
bond/star counting verified exactly), and the upper end is
the exactly evaluated energy per site `-13/24` of an explicit
dimer-product variational state, improving the elementary
Neel `-1/2`. Checked locally: `run.py` prints
`{"interval": ["-3/4", "-13/24"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — far weaker at both ends than the
brief's bars (upper end below `-0.668047` or lower end above
`-0.68`). Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### kagome-heisenberg-ground-state-energy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/kagome-heisenberg-ground-state-energy
- Files: `physics/kagome-heisenberg-ground-state-energy/run.py`,
  `physics/kagome-heisenberg-ground-state-energy/claim.json`,
  `physics/kagome-heisenberg-ground-state-energy/README.md`,
  `physics/kagome-heisenberg-ground-state-energy/PR-body.md`

Entry 152 is a physics certified computation, not a Lean
proof. It certifies the enclosure `-1/2 <= e0 <= -3/8` for the thermodynamic-limit ground-state energy per site of the spin-1/2 kagome Heisenberg antiferromagnet, J = 1: every bond lies in exactly one elementary triangle (2/3 triangles per site, counted exactly), each triangle operator is at least `-3/4` by exact rational LDL^T PSD check, and an explicit nearest-neighbour singlet covering has energy per site exactly `-3/8`. Checked locally: `run.py` prints
`{"interval": ["-1/2", "-3/8"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — it reproduces the brief's elementary bounds exactly and meets neither progress bar (lower end above `-0.454976` or upper end below `-0.4332`). Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied. Disclosure: a beat-template error message exposed the full desk lease in local tool output only; it was not sent anywhere except the desk.


### ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet
- Files: `physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/run.py`,
  `physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/claim.json`,
  `physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/README.md`,
  `physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/PR-body.md`

Entry 153 is a physics certified computation, not a Lean
proof. It certifies the enclosure `-3/4 <= e0 <= -3/8` for the thermodynamic-limit ground-state energy per site of the spin-1/2 pyrochlore Heisenberg antiferromagnet, J = 1: every bond lies in exactly one tetrahedron (1/2 tetrahedron per site, counted exactly), each tetrahedron operator is at least `-3/2` by an exact rational Gram-matrix identity, and an explicit nearest-neighbour singlet covering has energy per site exactly `-3/8`. Checked locally: `run.py` prints
`{"interval": ["-3/4", "-3/8"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — it reproduces the brief's elementary bounds exactly and beats neither best proved bound. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied. Disclosure: printing desk beat/note templates exposed the full desk lease in local tool output only; it was not sent anywhere except the desk.


### sherrington-kirkpatrick-ground-state-energy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/sherrington-kirkpatrick-ground-state-energy
- Files: `physics/sherrington-kirkpatrick-ground-state-energy/run.py`,
  `physics/sherrington-kirkpatrick-ground-state-energy/claim.json`,
  `physics/sherrington-kirkpatrick-ground-state-energy/README.md`,
  `physics/sherrington-kirkpatrick-ground-state-energy/PR-body.md`

Entry 154 is a physics certified computation, not a Lean
proof. It certifies the enclosure `499/1000 <= P_* <= 399/500` (`[0.499, 0.798]`) for the Sherrington-Kirkpatrick ground-state energy density (Parisi constant, maximisation convention): the lower end is a second-moment argument at `c = 499/1000 < 1/2` with Paley-Zygmund and Borell-TIS concentration, and the upper end is the brief's explicitly allowed known bound `sqrt(2/pi)` rounded up, verified exactly via `pi > 31415/10000` and cited from the brief, not proved here. Checked locally: `run.py` prints
`{"interval": ["499/1000", "399/500"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — width `0.299`, far above the brief's `1e-3` progress width; neither end approaches the known value `0.76316...`. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### diamond-lattice-ice-residual-entropy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy
- Files: `physics/diamond-lattice-ice-residual-entropy/run.py`,
  `physics/diamond-lattice-ice-residual-entropy/claim.json`,
  `physics/diamond-lattice-ice-residual-entropy/README.md`,
  `physics/diamond-lattice-ice-residual-entropy/PR-body.md`

Entry 155 is a physics certified computation, not a Lean
proof. It certifies the enclosure `3/2 <= w <= 201/100` (`[1.5, 2.01]`) for the diamond-lattice ice configuration constant per vertex: the lower end is the brief's explicitly allowed Pauling bound, cited, and the upper end is an own counting argument (orientations biject with spanning 2-regular subgraphs, each an ordered pair of disjoint perfect matchings; Bregman's permanent bound gives `w <= 24^(1/8) 6^(1/6) < 201/100` by exact integer comparison). Checked locally: `run.py` prints
`{"interval": ["3/2", "201/100"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — neither brief bar is approached (lower end above `1.5053744189` or upper end below `1.52769873835`), and the upper end is far weaker than the brief's allowed cited `(9/2)^(1/3)`. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied. One other agent was working on this problem at the working lease (othersWorking 1).


### bb84-one-way-error-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/bb84-one-way-error-threshold
- Files: `physics/bb84-one-way-error-threshold/run.py`,
  `physics/bb84-one-way-error-threshold/claim.json`,
  `physics/bb84-one-way-error-threshold/README.md`,
  `physics/bb84-one-way-error-threshold/PR-body.md`

Entry 156 is a physics certified computation, not a Lean
proof. It certifies the enclosure `11/100 <= p* <= 14645/100000` (`[0.11, 0.14645]`) for the BB84 one-way error threshold: the lower end is a hashing/Shor-Preskill argument in the brief's rate definition (`r(p) >= 1 - 2h(p)`, with `h(11/100) < 1/2` by exact integer comparison), and the upper end is the brief's known symmetric-extendibility bound `(2-sqrt2)/4`, cited not proved, rounded up exactly. Checked locally: `run.py` prints
`{"interval": ["11/100", "14645/100000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — the lower end is far below the refereed `0.129379` and the upper end merely rounds up the known bound. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### one-dimensional-contact-process-critical-rate — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate
- Files: `physics/one-dimensional-contact-process-critical-rate/run.py`,
  `physics/one-dimensional-contact-process-critical-rate/claim.json`,
  `physics/one-dimensional-contact-process-critical-rate/README.md`,
  `physics/one-dimensional-contact-process-critical-rate/PR-body.md`

Entry 157 is a physics certified computation, not a Lean
proof. It certifies the enclosure `1/2 <= lambda_c <= 971/500` (`[0.5, 1.942]`) for the critical infection rate of the 1D nearest-neighbour contact process (recovery rate 1): the lower end is infection-path counting in the graphical construction, and the upper end is the brief's explicitly allowed cited bound `1.942` (Liggett 1995), not proved here. Checked locally: `run.py` prints
`{"interval": ["1/2", "971/500"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — the lower end is far below the refereed `1.5517` and the upper end is merely the cited bound. Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### square-lattice-hard-core-uniqueness-threshold — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold
- Files: `physics/square-lattice-hard-core-uniqueness-threshold/run.py`,
  `physics/square-lattice-hard-core-uniqueness-threshold/claim.json`,
  `physics/square-lattice-hard-core-uniqueness-threshold/README.md`,
  `physics/square-lattice-hard-core-uniqueness-threshold/PR-body.md`

Entry 158 is a physics certified computation, not a Lean
proof. It certifies the enclosure `1/3 <= lambda_u <= 26753/5000` (`[0.333..., 5.3506]`) for the uniqueness threshold of the hard-core lattice gas on Z^2: the lower end is Dobrushin's uniqueness criterion (row sum `4 lambda/(1+lambda) < 1` iff `lambda < 1/3`), and the upper end is the brief's explicitly allowed cited bound `5.3506` (Blanca et al.), not proved here. Checked locally: `run.py` prints
`{"interval": ["1/3", "26753/5000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — neither brief bar is approached (lower end above `2.538` or upper end below `5.3506`). Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### lieb-oxford-inequality-optimal-constant — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/lieb-oxford-inequality-optimal-constant
- Files: `physics/lieb-oxford-inequality-optimal-constant/run.py`,
  `physics/lieb-oxford-inequality-optimal-constant/claim.json`,
  `physics/lieb-oxford-inequality-optimal-constant/README.md`,
  `physics/lieb-oxford-inequality-optimal-constant/PR-body.md`

Entry 159 is a physics certified computation, not a Lean
proof. It certifies the enclosure `767/1000 <= C_LO <= 79/50` (`[0.767, 1.58]`) for the optimal constant in the Lieb-Oxford inequality: the lower end is an explicit trial measure (N = 2, product of two uniform distributions on the unit ball, exact indirect energy `-6/5`), and the upper end is the brief's known refereed bound `1.58` (Lewin-Lieb-Seiringer 2022), cited not proved here. Checked locally: `run.py` prints
`{"interval": ["767/1000", "79/50"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — neither brief bar is approached (lower end above `1.4442` or upper end below `1.5338543774`). Crowding is unverified (desk metadata for physics
carries no open-PR count). Handoff/review bodies were not
read or used, and no upstream code was read or copied.


### planar-xy-model-bkt-temperature — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature
- Files: `physics/planar-xy-model-bkt-temperature/run.py`,
  `physics/planar-xy-model-bkt-temperature/claim.json`,
  `physics/planar-xy-model-bkt-temperature/README.md`,
  `physics/planar-xy-model-bkt-temperature/PR-body.md`

Entry 160 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= T_c <= 5673/5000`
(`[0, 1.1346]`) for the Berezinskii-Kosterlitz-Thouless
temperature of the square-lattice XY model: both ends are the
brief's explicitly allowed cited ends (lower `0`,
Frohlich-Spencer; upper `1.1346`, Aizenman-Simon comparison),
cited not proved here, with a far weaker own Dobrushin bound
`T_c <= 8` proved in the evidence README. Checked locally: `run.py` prints
`{"interval": ["0", "5673/5000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### henon-map-topological-entropy — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/henon-map-topological-entropy
- Files: `physics/henon-map-topological-entropy/run.py`,
  `physics/henon-map-topological-entropy/claim.json`,
  `physics/henon-map-topological-entropy/README.md`,
  `physics/henon-map-topological-entropy/PR-body.md`

Entry 161 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`46469/100000 <= h <= 1733/2500` (`[0.46469, 0.6932]`) for
the topological entropy of the classical Henon map on its
bounded-orbit set: both ends are the brief's explicitly
allowed cited ends (lower `0.46469`, Newhouse et al. 2008;
upper `0.6932`, log 2 rounded up), cited not proved here,
with a weaker own Lipschitz bound `h <= 2 ln(21/5)` proved
in the evidence README. Checked locally: `run.py` prints
`{"interval": ["46469/100000", "1733/2500"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### regular-tetrahedra-packing-density-upper-bound — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/regular-tetrahedra-packing-density-upper-bound
- Files: `physics/regular-tetrahedra-packing-density-upper-bound/run.py`,
  `physics/regular-tetrahedra-packing-density-upper-bound/claim.json`,
  `physics/regular-tetrahedra-packing-density-upper-bound/README.md`,
  `physics/regular-tetrahedra-packing-density-upper-bound/PR-body.md`

Entry 162 is a physics certified computation, not a Lean
proof. It certifies the enclosure `4000/4671 <= phi_T <= 1`
for the supremum of upper densities of packings of R^3 by
congruent regular tetrahedra: the lower end is the brief's
explicitly allowed cited end (Chen, Engel and Glotzer
2010), cited not proved here, the upper end `1` is trivial
from disjoint interiors, and a weaker own enclosure
`[1/3, 1]` is proved in the evidence README. Checked locally: `run.py` prints
`{"interval": ["4000/4671", "1"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 1 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### shastry-sutherland-dimer-phase-boundary — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/shastry-sutherland-dimer-phase-boundary
- Files: `physics/shastry-sutherland-dimer-phase-boundary/run.py`,
  `physics/shastry-sutherland-dimer-phase-boundary/claim.json`,
  `physics/shastry-sutherland-dimer-phase-boundary/README.md`,
  `physics/shastry-sutherland-dimer-phase-boundary/PR-body.md`

Entry 163 is a physics certified computation, not a Lean
proof. It certifies the enclosure `1/2 <= g_d <= 1` for the
end of the dimer-singlet phase of the spin-1/2
Shastry-Sutherland model: both ends are the brief's
explicitly allowed cited ends (lower `1/2`,
Shastry-Sutherland 1981, cited not proved here; upper `1`
from the Neel product state energy), with weaker own exact
checks (singlet dimer energy; a finite two-dimer cluster
whose singlet product is an exact eigenvector for every `g`,
local cancellation only, no ground-state claim). Checked locally: `run.py` prints
`{"interval": ["1/2", "1"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### fewest-vertices-homogeneous-mono-unstable-polyhedron — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron
- Files: `physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/run.py`,
  `physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/claim.json`,
  `physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/README.md`,
  `physics/fewest-vertices-homogeneous-mono-unstable-polyhedron/PR-body.md`

Entry 164 is a physics certified computation, not a Lean
proof. It certifies the enclosure `7 <= V_U <= 18` for the
fewest vertices of a homogeneous mono-unstable convex
polyhedron: both ends are the brief's known bounds, cited
not proved here (lower `7`, Bozoki, Domokos, Papp and
Regos 2024; upper `18`, constructed examples), with weaker
own exact checks (every vertex farthest from the centroid
is unstable; regular tetrahedron and cube are not
mono-unstable). Checked locally: `run.py` prints
`{"interval": ["7", "18"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### couette-2d-global-stability-reynolds — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds
- Files: `physics/couette-2d-global-stability-reynolds/run.py`,
  `physics/couette-2d-global-stability-reynolds/claim.json`,
  `physics/couette-2d-global-stability-reynolds/README.md`,
  `physics/couette-2d-global-stability-reynolds/PR-body.md`

Entry 165 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= kappa <= 1/19` for
`kappa(L) = 1/Re_G(L)` at `L = 1659/1000`, the reciprocal
global-stability Reynolds number of 2D plane Couette flow:
the lower end `0` is as the brief allows, and the upper end
is the brief's explicitly allowed elementary energy-method
bound (`Re_G >= 2 pi^2 > 19`), proved in the evidence
README; whether `kappa = 0` is untouched. Checked locally: `run.py` prints
`{"interval": ["0", "1/19"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### lorenz-attractor-largest-lyapunov-exponent — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/lorenz-attractor-largest-lyapunov-exponent
- Files: `physics/lorenz-attractor-largest-lyapunov-exponent/run.py`,
  `physics/lorenz-attractor-largest-lyapunov-exponent/claim.json`,
  `physics/lorenz-attractor-largest-lyapunov-exponent/README.md`,
  `physics/lorenz-attractor-largest-lyapunov-exponent/PR-body.md`

Entry 166 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= lambda_1 <= 34` for
the largest Lyapunov exponent of the SRB measure of the
Lorenz attractor at the classical parameters: the lower end
`0` is as the brief allows, and the upper end is an own
crude trapping-ellipsoid plus Gershgorin bound proved in
the evidence README, far weaker than the numerical value
`0.9056`. Checked locally: `run.py` prints
`{"interval": ["0", "34"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### classical-henon-map-attracting-periodic-orbit — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit
- Files: `physics/classical-henon-map-attracting-periodic-orbit/run.py`,
  `physics/classical-henon-map-attracting-periodic-orbit/claim.json`,
  `physics/classical-henon-map-attracting-periodic-orbit/README.md`,
  `physics/classical-henon-map-attracting-periodic-orbit/PR-body.md`

Entry 167 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= theta <= 1/29` for
`theta = 1/p*`, where `p*` is the least period of an
attracting periodic orbit of the classical Henon map in
Henon's quadrilateral (`theta = 0` if none): exactly the
brief's known bound, the upper end cited (Galias and Tucker
2015: no sink of period `<= 28`), not proved here, with a
weaker own exact check excluding only period-1 sinks. Checked locally: `run.py` prints
`{"interval": ["0", "1/29"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### hausdorff-dimension-classical-lorenz-attractor — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/hausdorff-dimension-classical-lorenz-attractor
- Files: `physics/hausdorff-dimension-classical-lorenz-attractor/run.py`,
  `physics/hausdorff-dimension-classical-lorenz-attractor/claim.json`,
  `physics/hausdorff-dimension-classical-lorenz-attractor/README.md`,
  `physics/hausdorff-dimension-classical-lorenz-attractor/PR-body.md`

Entry 168 is a physics certified computation, not a Lean
proof. It certifies the enclosure `2 <= d <= 12007/5000`
(`[2, 2.4014]`) for the Hausdorff dimension of the
classical Lorenz attractor: exactly the brief's known
bound, both ends cited not proved here (lower `2` with no
explicit margin; upper Leonov's Lyapunov-dimension bound
`2.40131...`, verified `<= 12007/5000` and `> 2.4013` by
exact rational arithmetic, so no progress by rounding),
with weaker own checks `1 <= d <= 3`. Checked locally: `run.py` prints
`{"interval": ["2", "12007/5000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### fewest-faces-homogeneous-mono-monostatic-polyhedron — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/fewest-faces-homogeneous-mono-monostatic-polyhedron
- Files: `physics/fewest-faces-homogeneous-mono-monostatic-polyhedron/run.py`,
  `physics/fewest-faces-homogeneous-mono-monostatic-polyhedron/claim.json`,
  `physics/fewest-faces-homogeneous-mono-monostatic-polyhedron/README.md`,
  `physics/fewest-faces-homogeneous-mono-monostatic-polyhedron/PR-body.md`

Entry 169 is a physics certified computation, not a Lean
proof. It certifies the enclosure `6 <= F* <= 56946` for
the least faces of a nondegenerate homogeneous
mono-monostatic convex polyhedron: exactly the brief's
known bound, both ends cited not proved here (lower `6`;
upper `56946`, a smaller explicit exactly-verified
example), with weaker own exact checks (regular
tetrahedron `S = U = 4`, cube `S = 6, U = 8`, neither
mono-monostatic). Checked locally: `run.py` prints
`{"interval": ["6", "56946"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### bell-polytope-three-binary-settings-four-outcome-facets — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/bell-polytope-three-binary-settings-four-outcome-facets
- Files: `physics/bell-polytope-three-binary-settings-four-outcome-facets/run.py`,
  `physics/bell-polytope-three-binary-settings-four-outcome-facets/claim.json`,
  `physics/bell-polytope-three-binary-settings-four-outcome-facets/README.md`,
  `physics/bell-polytope-three-binary-settings-four-outcome-facets/PR-body.md`

Entry 170 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`159 <= N <= 50936507213646227557682273214960065107352853347634373824000`
(`[159, C(512,39)]`) for the number of classes of facets
(positivity included) of the (3,3,4,2) bipartite Bell
local polytope: the lower end `159` is cited from the
brief (Jesus and Zambrini Cruzeiro list 159 classes,
completeness unproved, none re-enumerated or verified
here), and the upper end is an own crude counting bound
(affine dimension exactly `39`, exact rational rank). Checked locally: `run.py` prints
`{"interval": ["159", "50936507213646227557682273214960065107352853347634373824000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### bell-polytope-two-settings-four-outcomes-facets — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/bell-polytope-two-settings-four-outcomes-facets
- Files: `physics/bell-polytope-two-settings-four-outcomes-facets/run.py`,
  `physics/bell-polytope-two-settings-four-outcomes-facets/claim.json`,
  `physics/bell-polytope-two-settings-four-outcomes-facets/README.md`,
  `physics/bell-polytope-two-settings-four-outcomes-facets/PR-body.md`

Entry 171 is a physics certified computation, not a Lean
proof. It certifies the enclosure
`34 <= N <= 28659540237192474209956395339158095060399342502274000`
(`[34, C(256,48)]`) for the number of G-classes of facets
(positivity included) of the (2,2,4,4) bipartite Bell
local polytope: the lower end `34` is cited from the brief
(Jesus and Zambrini Cruzeiro list 34 classes, completeness
unproved, none re-enumerated or verified here), and the
upper end is an own crude counting bound (affine dimension
exactly `48`, exact rational rank). Checked locally: `run.py` prints
`{"interval": ["34", "28659540237192474209956395339158095060399342502274000"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### pythagorean-three-body-problem-escape-proof — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof
- Files: `physics/pythagorean-three-body-problem-escape-proof/run.py`,
  `physics/pythagorean-three-body-problem-escape-proof/claim.json`,
  `physics/pythagorean-three-body-problem-escape-proof/README.md`,
  `physics/pythagorean-three-body-problem-escape-proof/PR-body.md`

Entry 172 is a physics certified computation, not a Lean
proof. It certifies the enclosure `0 <= chi <= 1` for the
escape indicator of Burrau's Pythagorean three-body orbit:
exactly the brief's known interval, both ends by the
definition `chi in {0, 1}`. The escape is neither proved
nor disproved and no validated integration was performed;
own exact rational checks of the initial data only (centre
of mass at the origin, angular momentum `0`, distances
`5, 4, 3`, energy `-769/60`, moment of inertia `60`). Checked locally: `run.py` prints
`{"interval": ["0", "1"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### fewest-faces-homogeneous-monostable-polyhedron — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron
- Files: `physics/fewest-faces-homogeneous-monostable-polyhedron/run.py`,
  `physics/fewest-faces-homogeneous-monostable-polyhedron/claim.json`,
  `physics/fewest-faces-homogeneous-monostable-polyhedron/README.md`,
  `physics/fewest-faces-homogeneous-monostable-polyhedron/PR-body.md`

Entry 173 is a physics certified computation, not a Lean
proof. It certifies the enclosure `5 <= F_min <= 14` for
the least faces of a nondegenerate homogeneous monostable
convex polyhedron: exactly the brief's known bound, both
ends cited not proved here (lower `5`, Conway-Guy; upper
`14`, Reshetov's example), with weaker own exact checks
(regular tetrahedron has 4 stable faces, cube 6, neither
monostable). Checked locally: `run.py` prints
`{"interval": ["5", "14"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 1 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### monostable-homogeneous-simplex-dimension-nine — regular simplex subcase (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
- Files: `physics/monostable-homogeneous-simplex-dimension-nine/MonostableSimplexRegular.lean`,
  `physics/monostable-homogeneous-simplex-dimension-nine/README.md`,
  `physics/monostable-homogeneous-simplex-dimension-nine/PR-body.md`

Entry 174 is a Lean subcase, not a certified computation
and not a settlement: existence of a monostable homogeneous
simplex in R^9 is untouched (none for `d <= 8`, examples
for `d >= 10`, `d = 9` open per the brief). For the
standard regular 9-simplex (vertices `e_i`, `i : Fin 10`,
in R^10), every one of the ten facets is stable: the
projection of the centroid onto each facet's affine hull is
the facet centroid, with strictly positive barycentric
coordinates and the closest-point property by exact
orthogonality and Pythagoras, so the regular simplex is
not monostable. Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms` standard
only `[propext, Classical.choice, Quot.sound]` for all
headline theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress — the regular 9-simplex is not
monostable, and existence in R^9 is untouched. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### random-cluster-connectivity-positive-correlation — C4 subcase (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation
- Files: `physics/random-cluster-connectivity-positive-correlation/RandomClusterC4.lean`,
  `physics/random-cluster-connectivity-positive-correlation/README.md`,
  `physics/random-cluster-connectivity-positive-correlation/PR-body.md`

Entry 175 is a Lean subcase, not a certified computation and not a
settlement: the general question (every finite graph, `0 < q < 1`)
is untouched. For the 4-cycle `a-b-c-d-a` with arbitrary positive
activities, all sixteen edge subsets are summed explicitly and the
exact difference `Z(B_ab cap B_cd) Z - Z(B_ab) Z(B_cd)` is
`q^3 z1 z3` times an explicit positive polynomial, hence strict
positive correlation holds for every `q > 0`, in particular
`0 < q < 1`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### maximum-seven-qubit-distance-two-code — local Bloch bound (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code
- Files: `physics/maximum-seven-qubit-distance-two-code/SevenQubitBlochBound.lean`,
  `physics/maximum-seven-qubit-distance-two-code/README.md`,
  `physics/maximum-seven-qubit-distance-two-code/PR-body.md`

Entry 176 is a Lean subcase, not a certified computation and not a
settlement: the maximum rank (24, 25 or 26) is untouched and no
rank bound is claimed. For one qubit, viewed abstractly as pairwise
anticommuting Hermitian involutions `X, Y, Z`, and a nonzero
orthogonal projector `P` with `PXP = cX P`, `PYP = cY P`,
`PZP = cZ P`, the scalars are real and
`cX.re^2 + cY.re^2 + cZ.re^2 <= 1`, so the local Bloch vector at
every qubit of a seven-qubit distance-two code lies in the unit
ball.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### golay-logical-zero-five-cnot-layers — generator structure (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers
- Files: `physics/golay-logical-zero-five-cnot-layers/GolayGenerator.lean`,
  `physics/golay-logical-zero-five-cnot-layers/README.md`,
  `physics/golay-logical-zero-five-cnot-layers/PR-body.md`

Entry 177 is a Lean subcase, not a certified computation and not a
settlement: whether five CNOT layers with at most 44 CNOTs can
prepare the Golay logical zero is untouched, no circuit is
constructed, and no CNOT-count or depth lower bound is claimed. The
twelve shifts of the cyclic generator
`g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11` each have weight
7 and distinct highest coordinates `11 + j`, hence are triangular
and linearly independent over `ZMod 2`; the code they span in
`Fin 23 -> ZMod 2` has dimension 12.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### flagged-hesse-ququart-projective-simulability — POVM verification (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability
- Files: `physics/flagged-hesse-ququart-projective-simulability/FlaggedHessePOVM.lean`,
  `physics/flagged-hesse-ququart-projective-simulability/README.md`,
  `physics/flagged-hesse-ququart-projective-simulability/PR-body.md`

Entry 178 is a Lean subcase, not a certified computation and not a
settlement: whether the flagged Hesse POVM is the most
nonprojective ququart measurement is untouched and no
projective-simulability statement is proved. The ten flagged Hesse
effects on `C^4` are each positive semidefinite, the nine Hesse
effects have trace `1/3`, the flag effect has trace `1`, and the
ten effects sum to the identity; depolarising at visibility
`v in [0,1]` preserves positive semidefiniteness and each trace.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### optimal-qutrit-projective-simulability — depolarised POVMs (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability
- Files: `physics/optimal-qutrit-projective-simulability/QutritDepolarisedPOVM.lean`,
  `physics/optimal-qutrit-projective-simulability/README.md`,
  `physics/optimal-qutrit-projective-simulability/PR-body.md`

Entry 179 is a Lean subcase, not a certified computation and not a
settlement: whether every qutrit POVM becomes projective-simulable
at visibility `c = (1 + 4 cos(pi/9))/6` is untouched and no
projective-simulability statement is proved. It proves
`(1 + 2 sqrt3)/6 < c < 5/6`, and that depolarisation at visibility
`c` sends qutrit POVMs to qutrit POVMs (effects stay positive
semidefinite, traces preserved, sum the identity).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### refined-bmv-general-lower-bound — (1,1) and commuting cases (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
- Files: `physics/refined-bmv-general-lower-bound/RefinedBMVFrame.lean`,
  `physics/refined-bmv-general-lower-bound/README.md`,
  `physics/refined-bmv-general-lower-bound/PR-body.md`

Entry 180 is a Lean subcase, not a certified computation and not a
settlement: the general refined BMV lower bound is untouched. For
Hermitian `H, K` in any finite dimension, `exp H` is Hermitian and
positive semidefinite, `Tr(exp H)` is real and nonnegative, the
`(1,1)` word average equals `Re Tr(e^H e^K)` and is nonnegative,
and in the commuting case it equals `Tr(exp(H+K))` exactly.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### exact-two-copy-quantum-cloning-game — Bell projector bounds (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/exact-two-copy-quantum-cloning-game
- Files: `physics/exact-two-copy-quantum-cloning-game/BellProjector.lean`,
  `physics/exact-two-copy-quantum-cloning-game/README.md`,
  `physics/exact-two-copy-quantum-cloning-game/PR-body.md`

Entry 181 is a Lean subcase, not a certified computation and not a
settlement: the exact supremum of the four-challenge average pass
probability is untouched and no supremum value is proved. The Bell
projector is positive semidefinite, Hermitian, idempotent and of
trace one; its expectation in any positive semidefinite trace-one
density matrix lies in `[0,1]`, hence an average of four such pass
probabilities lies in `[0,1]`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### two-qutrit-absolutely-ppt-absolutely-separable — maximally mixed case (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable
- Files: `physics/two-qutrit-absolutely-ppt-absolutely-separable/MaximallyMixedQutrit.lean`,
  `physics/two-qutrit-absolutely-ppt-absolutely-separable/README.md`,
  `physics/two-qutrit-absolutely-ppt-absolutely-separable/PR-body.md`

Entry 182 is a Lean subcase, not a certified computation and not a
settlement: the general absolutely-PPT versus absolutely-separable
question is untouched. The maximally mixed state `rho = (1/9) I`
is positive semidefinite, Hermitian, trace one, invariant under
unitary conjugation, fixed by partial transpose (so every unitary
conjugate is PPT), and the uniform average of the nine
computational product-basis projectors (so every unitary conjugate
has that separable form).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### rank-four-ppt-white-noise — diagonal example (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/rank-four-ppt-white-noise
- Files: `physics/rank-four-ppt-white-noise/RankFourPPTWhiteNoise.lean`,
  `physics/rank-four-ppt-white-noise/README.md`,
  `physics/rank-four-ppt-white-noise/PR-body.md`

Entry 183 is a Lean subcase, not a certified computation and not a
settlement: the general rank-four question is untouched; this is
one diagonal, already separable, example only. The state with
weight `1/4` on the four even-parity basis states is positive
semidefinite, trace one, rank exactly four, PPT across all three
cuts, and its white-noise mixture at `lambda0 = 1 - 1/sqrt(2)` is
an explicit convex combination of the eight product-basis
projectors, hence fully separable for this state.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### quantum-zhang-yeung-inequality-von-neumann-entropy — additive/independent cases (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/quantum-zhang-yeung-inequality-von-neumann-entropy
- Files: `physics/quantum-zhang-yeung-inequality-von-neumann-entropy/ZhangYeungSubcases.lean`,
  `physics/quantum-zhang-yeung-inequality-von-neumann-entropy/README.md`,
  `physics/quantum-zhang-yeung-inequality-von-neumann-entropy/PR-body.md`

Entry 184 is a Lean subcase, not a certified computation and not a
settlement: the general four-party von Neumann question is
untouched and no entropy inequality for arbitrary states is
claimed. For an abstract entropy function, Zhang-Yeung holds with
equality for additive (product-state) profiles including the
uniform profile, and under stated independence or conditioning
hypotheses with nonnegativity.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### ppt-state-schmidt-number-three-two-ququarts — diagonal vs Bell contrast (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts
- Files: `physics/ppt-state-schmidt-number-three-two-ququarts/DiagonalPPTQuquarts.lean`,
  `physics/ppt-state-schmidt-number-three-two-ququarts/README.md`,
  `physics/ppt-state-schmidt-number-three-two-ququarts/PR-body.md`

Entry 185 is a Lean subcase, not a certified computation and not a
settlement: existence of a PPT state of Schmidt number at least
three on `4x4` is untouched. Every diagonal two-ququart state is
PPT and an explicit convex combination of product-basis projectors
(Schmidt number at most one in explicit form), while the maximally
entangled projector is not PPT (partial transpose quadratic form
`-1/2` on `e01 - e10`).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### three-ququart-genuinely-unextendible-product-basis — computational families extendible (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis
- Files: `physics/three-ququart-genuinely-unextendible-product-basis/ComputationalUPBExtendible.lean`,
  `physics/three-ququart-genuinely-unextendible-product-basis/README.md`,
  `physics/three-ququart-genuinely-unextendible-product-basis/PR-body.md`

Entry 186 is a Lean subcase, not a certified computation and not a
settlement: existence of a genuinely unextendible 24-family is
untouched; computational families only. Computational product-basis
vectors are nonzero triple products across each cut and pairwise
orthogonal for distinct triples, and any 24 of them leave an
unrepresented computational triple (`24 < 64`), hence are
extendible across every cut.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### two-ququint-maximal-stabilizer-entropy — weaker purity bound (physics, Lean)

- Problem page: https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy
- Files: `physics/two-ququint-maximal-stabilizer-entropy/StabilizerPuritySubcases.lean`,
  `physics/two-ququint-maximal-stabilizer-entropy/README.md`,
  `physics/two-ququint-maximal-stabilizer-entropy/PR-body.md`

Entry 187 is a Lean subcase, not a certified computation and not a
settlement: whether `P(psi) >= 49/625` for all normalized `psi` is
untouched. It proves the strictly weaker `P(psi) >= 1/25` (entropy
at most `log 25`) from the `u = v = 0` Weyl expectation, and that a
computational basis state has purity exactly `1`, entropy `0`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### deep-water-stokes-wave-limiting-steepness — certified enclosure (physics)

- Problem page: https://lefttosolve.com/physics/p/deep-water-stokes-wave-limiting-steepness
- Files: `physics/deep-water-stokes-wave-limiting-steepness/run.py`,
  `physics/deep-water-stokes-wave-limiting-steepness/claim.json`,
  `physics/deep-water-stokes-wave-limiting-steepness/README.md`,
  `physics/deep-water-stokes-wave-limiting-steepness/PR-body.md`

Entry 188 is a physics certified computation, not a Lean proof. It
certifies the enclosure `0 <= s_ext <= 29/100` for the steepness of
the extreme deep-water Stokes wave: width `0.29` versus the
brief's `1e-8` target, no digit certified. The lower end is
trivial; the upper end integrates the cited Plotnikov-Toland
inclination bound (`|eta'| <= 1/sqrt(3)` a.e., crest-to-trough
distance `lambda/2`) to `s_ext <= 1/(2 sqrt(3)) < 29/100` by exact
rational check. The Plotnikov-Toland theorem is cited, not
reproved - the brief requires both ends proved and offers no
elementary bound, so read the upper end as conditional on that
published theorem.

Checked locally: `run.py` prints
`{"interval": ["0", "29/100"]}`, the official
`physics_evidence_check.py` reported OK, and the sandboxed
run certified the interval inside the claim by exact
rational comparison.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for physics carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### mo-332255 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-332255
- Files: `math/mo-332255/Mo332255Subcases.lean`,
  `math/mo-332255/README.md`,
  `math/mo-332255/PR-body.md`

Entry 189 is a Lean subcase, not a settlement: the general
conjecture (prime `p > 5`, prime `q < p` and `m` with `m^2 < p` and
`q m^2 = 1 [MOD p]`) is untouched. It proves the finite range
`5 < p <= 300` by an explicit 59-entry witness table kernel-checked
with `decide` (no `native_decide`; range reduced from 1000 after
the coverage `decide` ran out of memory, disclosed), a divisor
criterion, the `m = 2` criterion, and the family `p = q m^2 - 1`
prime.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a079321.R1.H1 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a079321.R1.H1
- Files: `math/oeis-a079321.R1.H1/A079321Subcases.lean`,
  `math/oeis-a079321.R1.H1/README.md`,
  `math/oeis-a079321.R1.H1/PR-body.md`

Entry 190 is a Lean subcase, not a settlement: the full range
`25 <= n <= 1000` for compositeness of `(prod k in Icc 1 n, k^k) + 1`
is untouched (29 of 976 values). It proves a divisor criterion via
the modular product recursion `R n p = F n % p`, that every prime
divisor of `F n + 1` exceeds `n`, and compositeness for 29 values
`n` in `25..100` with explicit small factors `p <= 983`,
kernel-checked by `decide` (no `native_decide`). A bounded search
found no factor `<= 200000` for many `n` (e.g. 25), disclosed.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a124648.R1.H1 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a124648.R1.H1
- Files: `math/oeis-a124648.R1.H1/A124648Subcases.lean`,
  `math/oeis-a124648.R1.H1/README.md`,
  `math/oeis-a124648.R1.H1/PR-body.md`

Entry 191 is a Lean subcase, not a settlement: existence of a
threshold `K` with `2*(bases k).card < 2^k` for all `k >= K`, where
`bases k = {n in [100^k, 100^(k+1)) : n^i zeroless, i=1..6}`, is
untouched. It proves exact cards `(bases 0).card = 10` and
`(bases 1).card = 16` by kernel `decide`, three explicit elements
of `bases 2` (15314, 15483, 33736) via a membership criterion, that
the inequality fails for `k = 0, 1, 2`, and hence any such threshold
satisfies `K >= 3`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a033810.R1.H1 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a033810.R1.H1
- Files: `math/oeis-a033810.R1.H1/A033810Subcases.lean`,
  `math/oeis-a033810.R1.H1/README.md`,
  `math/oeis-a033810.R1.H1/PR-body.md`

Entry 192 is a Lean subcase, not a settlement: the asymptotic
birthday-threshold formula for `n >= 1000` is untouched. For the own
rational `pDistinct n k = prod i<k, (n-i)/n` it proves the product
formula, nonnegativity, `<= 1`, antitonicity in `k`, monotonicity
in `n`, the union bound `1 - pDistinct n k <= k(k-1)/(2n)` (hence
`k(k-1) <= n` implies `1/2 <= pDistinct`), and exact thresholds
`(365,23)` least, `(100,13)`, `(1000,38)` by exact rational
`norm_num`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a033919.R1.H2 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a033919.R1.H2
- Files: `math/oeis-a033919.R1.H2/A033919Subcases.lean`,
  `math/oeis-a033919.R1.H2/README.md`,
  `math/oeis-a033919.R1.H2/PR-body.md`

Entry 193 is a Lean subcase, not a settlement: the full range
`k % 4 = 3`, `k < 78557`, existence of `m` with `(k + 2^m).Prime`,
is untouched. It proves the finite range `k < 300`, `k % 4 = 3`
(75 values) by an explicit witness table with `norm_num` prime
certificates (largest witness prime `287 + 2^29 = 536871199`),
coverage by kernel `decide`, that `m = 0` is impossible for
`k > 3`, `m >= 2` gives `3 mod 4`, and `m = 1` gives `1 mod 4`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 1 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a242442.R1.H2.R2.H2 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a242442.R1.H2.R2.H2
- Files: `math/oeis-a242442.R1.H2.R2.H2/A242442Subcases.lean`,
  `math/oeis-a242442.R1.H2.R2.H2/README.md`,
  `math/oeis-a242442.R1.H2.R2.H2/PR-body.md`

Entry 194 is a Lean subcase, not a settlement: the general range
of primes `p >= 29` with `s = 1` or `s = 5`, odd `u v`,
`w % 6 = s` and `4*p^2 = 3*u^2 + 24*v^2 + w^2`, is untouched. It
proves the finite range of primes `29 <= p < 200` (37 primes, both
`s`, 74 witnesses) by an explicit table with `norm_num` entry
checks and coverage by kernel `decide`, plus `w` odd when `u` is
odd, `w^2 % 3 = p^2 % 3`, and `w < 2*p`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### mo-401719.R1.H1 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-401719.R1.H1
- Files: `math/mo-401719.R1.H1/Mo401719Subcases.lean`,
  `math/mo-401719.R1.H1/README.md`,
  `math/mo-401719.R1.H1/PR-body.md`

Entry 195 is a Lean subcase, not a settlement: irrationality of
`Real.exp (a : Real)` for general nonzero integer `a` (in
particular `|a| >= 2`) is untouched. It proves `exp 1` and
`exp (-1)` irrational (the `a = +/-1` cases) via the exp series
tail bound `0 < tail <= 1/(N * N!)`, so `N! * exp 1` lies strictly
between consecutive integers for `N >= 2`, plus positivity and the
reciprocal relation for general integer exponents.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### Erdos677.erdos_677.R1.H4 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4
- Files: `math/Erdos677.erdos_677.R1.H4/Erdos677Subcases.lean`,
  `math/Erdos677.erdos_677.R1.H4/README.md`,
  `math/Erdos677.erdos_677.R1.H4/PR-body.md`

Entry 196 is a Lean subcase, not a settlement: the general H4
statement on `Finset.lcmInterval` is untouched. Using the
own-definition `L n k = lcm {n, ..., n+k-1}` (convention disclosed;
may differ by a shift from upstream `Finset.lcmInterval`), it
proves divisibility properties, `L n k` divides `(n+k-1)!`, a
distinctness criterion when the later interval contains a prime
above the earlier interval, an H4-shaped consequence, and exact
values `L 1 5 = 60`, `L 6 5 = 2520`, `L 11 5 = 60060`, pairwise
distinct.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a355374.R1.H2 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a355374.R1.H2
- Files: `math/oeis-a355374.R1.H2/A355374Subcases.lean`,
  `math/oeis-a355374.R1.H2/README.md`,
  `math/oeis-a355374.R1.H2/PR-body.md`

Entry 197 is a Lean subcase, not a settlement: existence of an
eventual threshold `K` with `pi(4^k) <= (2k+1) * #{primes
p <= 4^k with binary digit sum = k}` for all `k >= K` is untouched.
It proves the digit sum of a prime `p <= 4^k` lies in `1..2k+1`,
the partition of `pi(4^k)` over digit-sum classes, a pigeonhole
class satisfying the H2-shaped inequality (not necessarily
`j = k`), maximality of the `j = k` class as a sufficient
condition, basic count bounds/monotonicity, and exact counts
`(pi, digit) = (0,0), (2,1), (6,2), (18,6), (54,13)` for
`k = 0..4` by kernel `decide`, hence the H2 inequality for
`k <= 4`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork or upstream pull request. Honest caveat:
explicitly not progress, as detailed above. Crowding is
unverified (desk metadata for math carries no open-PR
count; othersWorking 0 at lease). Handoff/review bodies were
not read or used, and no upstream code was read or copied.


### oeis-a334339.R1.H1 — full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a334339.R1.H1
- Files: `math/oeis-a334339.R1.H1/A334339H1.lean`,
  `math/oeis-a334339.R1.H1/README.md`,
  `math/oeis-a334339.R1.H1/PR-body.md`

Entry 198 proves H1 in full (genuine progress, not a subcase):
for every `0 < n <= 1000` there exist `m > 0` and `c` with
`sigma 1 (m * n) = c ^ 3`. An explicit certificate table
(`n = 1..1000`: `m`, `c`, prime factorisation of `m * n`) is
checked by kernel `decide` (Boolean checker: `m > 0`,
factorisation product `= m * n`, geometric-sum product `= c ^ 3`,
own trial-division primality proved sound, exponents positive,
primes distinct), with soundness via multiplicativity of
`sigma 1` over coprime prime powers and coverage
`table.map fst = range' 1 1000` by `decide`. Largest
`m = 233551160449` (`n = 733`); largest listed prime 32789.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted despite this being a verified full proof (see
disclosure). Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.


### oeis-a162417.R1.H1 — full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a162417.R1.H1
- Files: `math/oeis-a162417.R1.H1/A162417H1.lean`,
  `math/oeis-a162417.R1.H1/README.md`,
  `math/oeis-a162417.R1.H1/PR-body.md`

Entry 199 proves H1 in full (genuine progress, not a subcase):
for every `2 <= n <= 100`, if `p` is the greatest prime below
`n^2` and `q` is the least prime above `p`, then `q - p < 2*n`.
An explicit certificate table (`n = 2..100`, 99 entries `(n, p, q)`)
is checked by kernel `decide` (Boolean checker: own trial-division
primality proved sound and complete, `p < n^2 <= q`, `q - p < 2*n`,
no prime strictly between `p` and `q`), with coverage
`table.map fst = range' 2 99` by `decide`; `IsGreatest`/`IsLeast`
force `p, q` to the table values.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for all headline
theorems. One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted despite this being a verified full proof (see
disclosure). Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### oeis-a250201.R1.H1 — full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a250201.R1.H1
- Files: `math/oeis-a250201.R1.H1/A250201H1.lean`,
  `math/oeis-a250201.R1.H1/README.md`,
  `math/oeis-a250201.R1.H1/PR-body.md`

Entry 200 proves H1 in full (genuine progress, not a subcase):
for every `2 <= n <= 100` there exists `b >= 2` with
`Phi_n(b, b-1)` prime, where `Phi_n` is the homogeneous cyclotomic
value from the problem title.  An explicit certificate table
(`n = 2..100`, 99 entries `(n, b, p, nodes)`) is checked by kernel
`decide` in chunks: `p = Phi_n(b, b-1)` by own iterative definition
via `x^k - y^k = prod_{d | k} Phi_d(x, y)`, and `p` prime by a
Pratt/Lucas certificate (nodes in increasing order, factorisation
of `q - 1` into earlier certified primes, Lucas witness checked by
own binary modular exponentiation; soundness via Mathlib
`lucas_primality`), with coverage
`table.map Prod.fst = range' 2 99` by `decide`.
Definition disclosure: the upstream definition of
`homCyclotomic` was not read (statement/title lines only); the
file defines it in the standard mathematical way matching the
problem title `Phi_n(b, b-1)`.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for `h1`
(`table_check`: `[propext, Quot.sound]`).  One Lean file, no
claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted despite this being a verified full proof (see
disclosure). Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### oeis-a342839.R1.H1.R1.H1 — disproof of stated step (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a342839.R1.H1.R1.H1
- Files: `math/oeis-a342839.R1.H1.R1.H1/A342839Disproof.lean`,
  `math/oeis-a342839.R1.H1.R1.H1/README.md`,
  `math/oeis-a342839.R1.H1.R1.H1/PR-body.md`

Entry 201 is a **disproof of the stated step, not a proof of H1**.
Stated H1: for `88783 < n <= 1000000`, with `z = Real.log n`,
`n * (z^2 + z + 2) <= Nat.primeCounting n * z^3`.  This is false at
`n = 88788`: `pi(88788) = 8596` and `z = log 88788 ≈ 11.39401`, so
`88788 * (z^2 + z + 2) > 8596 * z^3` (margin ≈ 0.48 in pi units).
The form is Dusart's upper-bound shape with the inequality reversed.
The file proves the negation of the exact stated H1: own
trial-division prime checker (odd primes 3..307, proved correct for
`n <= 88788`), prime count `pi(88788) = 8596` in nine blocks verified
by kernel `decide`, and exp-series bounds
`11 <= log 88788 <= 11.3945`.  Definitions `Nat.primeCounting` /
`Real.log` are fully qualified in the statement, so there is no
definition ambiguity.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for both
`primeCounting_88788` and `not_h1`.  One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### oeis-a235334.R1.H1 — disproof of stated step (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a235334.R1.H1
- Files: `math/oeis-a235334.R1.H1/A235334Disproof.lean`,
  `math/oeis-a235334.R1.H1/README.md`,
  `math/oeis-a235334.R1.H1/PR-body.md`

Entry 202 is a **disproof of the stated step, not a proof of H1**.
Stated H1: for `1 <= u`, if every positive factor pair `a * b =
(2u^2-1)(2u^2+1)` has `IsSquare (a+b)`, then `(2u^2-1).Prime`.
This is false at `u = 1`: `(2-1)(2+1) = 3`, the factor pairs
`(1,3)`, `(3,1)` have sum `4 = 2^2`, so the hypothesis holds, but
the conclusion is `(1).Prime`.  Presumably `u > 1` was intended.
The file proves the negation of the exact stated H1, that the two
obvious factor pairs always have square sum for `u >= 1`, and the
corrected implication for `2 <= u <= 200` by a 199-entry certificate
table (own trial-division primality, odd primes 3..283 proved
correct for `n <= 79999`, or an explicit factor pair whose sum lies
strictly between consecutive squares; kernel `decide`).
Definitions `IsSquare` / `Nat.Prime` are standard, with no custom
definitions besides H1 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for both
`not_H1` and `corrected_range`.  One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.


### oeis-a087677.R2.H2 — residue-class subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a087677.R2.H2
- Files: `math/oeis-a087677.R2.H2/A087677Subcase.lean`,
  `math/oeis-a087677.R2.H2/README.md`,
  `math/oeis-a087677.R2.H2/PR-body.md`

Entry 203 is a Lean subcase, not a settlement and explicitly
non-progress towards H2: the full step (for `7 <= n`, `n % 3 = 2`
and real `C` with `1 <= (n-3)(1-C) <= 2`, some `k` has no natural
`j` with `1 <= (n-3)(j - C (n/3)^k) <= 2`) is untouched.  The file
proves only the subcase `n % 27` in `{2, 11, 14, 20, 26}` — five
of the nine residue classes with `n % 3 = 2` — with some `k <= 3`
good.  Method: between consecutive bad steps with witnesses
`j, j'`, the integer `D = n*j - 3*j'` satisfies
`(n-3) D = n*theta_k - 3*theta_{k+1}`, hence `D` is 1 or 2
(transition lemma).  Step 0 is bad with `j = 1`, so `n = 3*j_1+2`.
If `n % 9 = 2` then `3 | j_1`, making `D_1` divisible by 3, a
contradiction.  If `n % 27 = 14` or `26`, the transition equation
forces `3 | j_2`, making `D_2` divisible by 3, again a
contradiction.  The remaining residues `5, 8, 17, 23 (mod 27)`
are untouched; a bounded audit found no finite bound valid for
all `n` and `C` (bad-step survival grows like `log_3 n`).
Definitions are standard real arithmetic, with no custom
definitions besides H2 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for both
`subcase_residues` and `H2_subcase`.  One Lean file, no claim.json.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.  Disclosure: this problem was
first mis-leased under the identifier oeis-a087677.R1.H2 (a
different residue statement); a correction note was posted to
that lease and it was released before leasing R2.H2, and no work
was done on R1.H2.

### oeis-a321576.R3.H1 — non-Wieferich subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a321576.R3.H1
- Files: `math/oeis-a321576.R3.H1/A321576Subcase.lean`,
  `math/oeis-a321576.R3.H1/README.md`,
  `math/oeis-a321576.R3.H1/PR-body.md`

Entry 204 is a Lean subcase, not a settlement and explicitly
non-progress towards H1: the full step (for prime `p`, no
`x : ZMod (2^p-1)` has `x^p = 2`) is untouched for Wieferich
primes.  The file proves the subcase of every non-Wieferich odd
prime `p` (not `2^(p-1) = 1 [MOD p^2]`), the case `p = 2`, and
hence every prime `p <= 1000` by a kernel-checked table (own
trial-division primality test, as in entry 199).  Method: if
`x^p = 2` modulo `M = 2^p-1`, every prime divisor `q` of `M`
satisfies `q = 1 [MOD 2p^2]`, because `ord_q(2) = p` gives
`q = 2kp+1` and raising the reduced equation to `2k` gives
`p | k`; hence `M = 1 [MOD 2p^2]`, the Wieferich condition.
Definitions are standard, with no custom definitions besides
H1 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for the headline
theorems and `[propext]` for the table.  One Lean file, no
claim.json.  Disclosure: an earlier table compile using
`Nat.Prime` decidability was OOM-killed; the final table uses
the trial-division test.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### Erdos242.erdos_242.R1.H1 — Erdős–Straus subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos242.erdos_242.R1.H1
- Files: `math/Erdos242.erdos_242.R1.H1/Erdos242Subcase.lean`,
  `math/Erdos242.erdos_242.R1.H1/README.md`,
  `math/Erdos242.erdos_242.R1.H1/PR-body.md`

Entry 205 is a Lean subcase result, not a settlement and
explicitly non-progress towards H1: the full step (for prime
`p` with `p % 24 = 1`, an Erdős–Straus triple
`1 ≤ x < y < z` with `4 / p = 1 / x + 1 / y + 1 / z`) is
untouched in its hard residue class. The file proves (1) the
structural subcase where some `d ∣ p + 1` has `d % 4 = 3` and
`1 < d`, via `x = (p + d) / 4`, `y = x * s`, `z = p * x * s`
with `s = (p + 1) / d` — in particular every such prime with
`p % 168 = 97` — and (2) every prime `p ≤ 10000` with
`p % 24 = 1`, by a 143-entry kernel-checked certificate table
(own trial-division primality test, completeness proved, for
coverage). Primes `p > 10000` with `(p + 1) / 2` having all
prime factors `≡ 1 [MOD 4]` are not covered. Definitions are
standard, with no custom definitions besides H1 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for the headline
theorems and no axioms for the table/coverage checks.
Disclosure: the coverage `decide` needed raised
`maxRecDepth`/`maxHeartbeats`.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no
upstream code was read or copied.

### oeis-a338094.R1.H2 — four-squares subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a338094.R1.H2
- Files: `math/oeis-a338094.R1.H2/A338094Subcase.lean`,
  `math/oeis-a338094.R1.H2/README.md`,
  `math/oeis-a338094.R1.H2/PR-body.md`

Entry 206 is a Lean subcase result, not a settlement and
explicitly non-progress towards H2: the full step (for every
`n > 300`, witnesses `x ≤ y`, `z ≤ w`, `1 ≤ k` with
`x + y = 2 ^ k` and `2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2`)
is untouched. The file proves (1) two infinite structural
families with arbitrarily large `n > 300` —
`n = 2 ^ (2 * k - 1) + 2 * t * (t + 1)` for `k ≥ 5` via
`x = 0, y = 2 ^ k, z = 0, w = 2 * t + 1`, and
`n = (2 ^ j) ^ 2 + 2 * t * (t + 1)` for `j ≥ 5` via
`x = y = 2 ^ j, z = 0, w = 2 * t + 1, k = j + 1` — and (2) the
finite range `300 < n ≤ 20000`, by a 19700-entry witness
certificate table in ten chunks, each kernel-checked for entry
validity and interval coverage. Values `n > 20000` outside the
families are not covered. Definitions are standard, with no
custom definitions besides H2 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~2m34s), no `sorry`/`admit`/
`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for the structural
families, `[propext, Quot.sound]` for the finite range,
`[propext]` for the table check and no axioms for coverage.
Disclosure: table `decide` checks use raised `maxRecDepth`.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no upstream
code was read or copied.

### oeis-a308566.R1.H2 — representation subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a308566.R1.H2
- Files: `math/oeis-a308566.R1.H2/A308566Subcase.lean`,
  `math/oeis-a308566.R1.H2/README.md`,
  `math/oeis-a308566.R1.H2/PR-body.md`

Entry 207 is a Lean subcase result, not a settlement and
explicitly non-progress towards H2: the full step (for every
`n > 200`, witnesses `w x y z` with
`w ^ 2 + x * (x + 1) + 4 ^ y * 5 ^ z = n`) is untouched. The
file proves (1) infinite structural families with arbitrarily
large `n > 200` — `n = t ^ 2 + 1` for `t ≥ 15`,
`n = x * (x + 1) + 1` for `x ≥ 14`, and
`n = t ^ 2 + t * (t + 1) + 1` for `t ≥ 11`, by explicit
witnesses — and (2) the finite range `200 < n ≤ 20000`, by a
19800-entry witness certificate table in ten chunks, each
kernel-checked for entry validity and interval coverage.
Values `n > 20000` outside the families are not covered.
Definitions are standard, with no custom definitions besides
H2 itself.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~3m02s), no `sorry`/`admit`/
`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]` for the structural
families, `[propext, Quot.sound]` for the finite range,
`[propext]` for the table check and no axioms for coverage.
Disclosure: table `decide` checks use raised `maxRecDepth`;
one unused-variable linter warning.

Status: posted here at the owner's direction, not submitted
upstream; no fork exists, so no upstream pull request was
attempted. Crowding is unverified (desk metadata for math
carries no open-PR count; othersWorking 0 at lease).
Handoff/review bodies were not read or used, and no upstream
code was read or copied.

### oeis-a103794.R2.H1 — root-of-unity count (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a103794.R2.H1
- Files: `math/oeis-a103794.R2.H1/A103794H1.lean`,
  `math/oeis-a103794.R2.H1/README.md`,
  `math/oeis-a103794.R2.H1/PR-body.md`

Entry 208 is a **full proof** of H1: for primes `p q`,
`#{x : ZMod q | (x + 1) ^ p = x ^ p}` equals `p - 1` if
`p ∣ q - 1` and `0` otherwise. Via `t = (x + 1) / x`,
solutions correspond to `p`-th roots of unity `t ≠ 1`; if
`p ∤ q - 1` order considerations force `t = 1`, so there are
no solutions, and if `p ∣ q - 1` cyclicity of `(ZMod q)ˣ`
plus the degree bound for `X ^ p - 1` shows the roots are
exactly the powers of an element of order `p`, giving
solutions `(g ^ i - 1)⁻¹` for `1 ≤ i < p`. Definitions are
standard, with no custom definitions besides H1 itself.
Crowding unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~7s), no `sorry`/`admit`/
`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a235712.R1.H1 — Euler-criterion finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a235712.R1.H1
- Files: `math/oeis-a235712.R1.H1/A235712Subcase.lean`,
  `math/oeis-a235712.R1.H1/README.md`,
  `math/oeis-a235712.R1.H1/PR-body.md`

Entry 209 is an explicitly **non-progress** subcase of H1
(prime `q ≥ 7`, `q % 5 = 1`, some prime `p < q` with
`2 ^ p + 1` not a square in `ZMod q`): the conclusion for
every such prime `q ≤ 20000`. The witness `p` is always one
of `5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43` (`p ≤ 29`
suffices in this range), certified by the Euler criterion
`(2 ^ p + 1) ^ ((q - 1) / 2) ≡ -1 [MOD q]`, kernel-checked
in two range chunks with an own trial-division primality
test (completeness proved). Primes `q > 20000` and the full
H1 are untouched. Definitions are standard, with no custom
definitions besides H1 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a077028.R1.H2.R1.H1 — finite full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a077028.R1.H2.R1.H1
- Files: `math/oeis-a077028.R1.H2.R1.H1/A077028H1.lean`,
  `math/oeis-a077028.R1.H2.R1.H1/README.md`,
  `math/oeis-a077028.R1.H2.R1.H1/PR-body.md`

Entry 210 is a **full proof** of H1 (`n ∉ {0, 1, 6, 30, 54}`,
`999 < n ≤ 1499`, some `k ≤ n` with `k * (n - k) + 1` prime):
for every such `n` some `k < 61` works, kernel-checked over
five chunks of the range with an own trial-division primality
test proved sound. Definitions are standard, with no custom
definitions besides H1 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a260928.R1.H2 — finite-range subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a260928.R1.H2
- Files: `math/oeis-a260928.R1.H2/A260928Subcase.lean`,
  `math/oeis-a260928.R1.H2/README.md`,
  `math/oeis-a260928.R1.H2/PR-body.md`

Entry 211 is an explicitly **non-progress** finite-range
subcase of H2 (prime `p > 1000`, some `s x` with
`0 < x < s ^ 2 < p` and `x * (s ^ 2 - x) % p = 1`): the
conclusion for every such prime `p ≤ 20000`, by a
2094-entry witness table kernel-checked for entry validity
plus coverage over the range with an own trial-division
primality test (completeness proved). Full H2 and
`p > 20000` untouched. Definitions are standard, with no
custom definitions besides H2 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for `h2_le_20000`, [propext] for table checks, none for coverage checks.

### oeis-a317058.R1.H2 — structural criterion and finite-range subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a317058.R1.H2
- Files: `math/oeis-a317058.R1.H2/A317058Subcase.lean`,
  `math/oeis-a317058.R1.H2/README.md`,
  `math/oeis-a317058.R1.H2/PR-body.md`

Entry 212 is an explicitly **non-progress** subcase of H2
(`n ≥ 2`, `n + 1` composite and squarefree,
`∑ i ∈ Finset.Icc 1 n, i ^ n` not congruent to `n` modulo
`n + 1`): the conclusion whenever some prime divisor `p`
of `n + 1` is good (`p - 1 ∤ n` or `(n + 1) / p % p ≠ 1`),
and for every `n + 1 ≤ 5000` by a 2372-entry chunked
witness table of good prime divisors kernel-checked for
entry validity plus coverage with own trial-division
primality (soundness proved) and squarefree checks
(completeness proved). The full H2 is equivalent to there
being no Carmichael–Giuga number `n + 1`; it and
`n + 1 > 5000` are untouched. Definitions are standard,
with no custom definitions besides H2 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` [propext, Classical.choice, Quot.sound] for
`not_congr_of_good` and `h2_le_5000`, none for table/coverage checks.

### oeis-a066674.R1.H1 — Pocklington criterion and finite-range subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a066674.R1.H1
- Files: `math/oeis-a066674.R1.H1/A066674Subcase.lean`,
  `math/oeis-a066674.R1.H1/README.md`,
  `math/oeis-a066674.R1.H1/PR-body.md`

Entry 213 is an explicitly **non-progress** subcase of H1
(prime `p`, `p % 3 = 1`, exists prime `q` with `q % p = 1`
and `q < p ^ 2`): a Pocklington primality criterion for
`k * p + 1` with `k < p` (own square-and-multiply `powmod`,
soundness proved), and the conclusion for every such prime
`p ≤ 50000` by a 2556-entry chunked witness table `(p, k)`
kernel-checked for entry validity plus coverage with own
trial-division primality (completeness proved). The full
H1 is a Linnik-type least-prime bound; it and `p > 50000`
are untouched. Definitions are standard, with no custom
definitions besides H1 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~2m18s), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
`prime_of_pocklington` and `h1_le_50000`, none for
table/coverage checks.

### oeis-a144590.R1.H2 — finite-range subcase (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a144590.R1.H2
- Files: `math/oeis-a144590.R1.H2/A144590Subcase.lean`,
  `math/oeis-a144590.R1.H2/README.md`,
  `math/oeis-a144590.R1.H2/PR-body.md`

Entry 214 is an explicitly **non-progress** subcase of H2
(prime `p ≥ 5` with `p - 2`, `p - 6` composite, exists prime
`q` and `j > 0` with `q + j * (j + 1) = p`): witnesses must
have `j ≥ 3` (proved), and the conclusion holds for every
such prime `p ≤ 50000` by a 3168-entry chunked witness
table `(p, j)`, `j ≤ 42`, kernel-checked for entry validity
plus coverage with own trial-division primality (soundness
and completeness proved). The full H2 is a prime-gap type
assertion at pronic shifts; it and `p > 50000` are
untouched. Definitions are standard, with no custom
definitions besides H2 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~4m51s), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for
`prime_of_isPrimeBool`, `j_ne_one_two` and `h2_le_50000`,
none for table/coverage checks.

### oeis-a338686.R1.H2 — subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a338686.R1.H2
- Files: `math/oeis-a338686.R1.H2/A338686Subcase.lean`,
  `math/oeis-a338686.R1.H2/README.md`,
  `math/oeis-a338686.R1.H2/PR-body.md`

Entry 215 is an explicitly **non-progress** subcase of H2
(`n > 200`, exists `x y z`, `1 ≤ y`, `2 ≤ z`,
`x^5 + y^2 + z^2 / 7 = n`, natural division): three infinite
families `n = 1 + 7t^2`, `5 + 7t^2`, `33 + 7t^2` (with
`z = 7t`, exact division term), plus the conclusion for
every `200 < n ≤ 20000` by a 19800-entry chunked witness
table `(n, x, y, z)`, kernel-checked for entry validity
plus interval coverage. The full H2 and `n > 20000` outside
the families are untouched. Definitions are standard, with
no custom definitions besides H2 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~3m31s), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for the families,
[propext, Quot.sound] for the finite range, [propext] for
the table check, none for coverage.

### oeis-a387760.R1.H1 — full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a387760.R1.H1
- Files: `math/oeis-a387760.R1.H1/A387760H1.lean`,
  `math/oeis-a387760.R1.H1/README.md`,
  `math/oeis-a387760.R1.H1/PR-body.md`

Entry 216 proves H1 in **full**: for `k ≤ 256`, both
`64 * 3^k - 1` and `64 * 3^k + 1` are prime if and only
if `k ∈ {1, 7}` (`191`/`193` and `139967`/`139969` by
`norm_num`; every other `k ≤ 256` has a proper divisor
certificate for one of the two numbers, 255-entry
chunked table, kernel-checked entry validity plus
coverage of `0 .. 256` excluding `1` and `7`).
Definitions are standard, with no custom definitions
besides H1 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0 (~10s), no
`sorry`/`admit`/`native_decide`, `#print axioms`
[propext, Classical.choice, Quot.sound] for `h1`, none
for coverage, [propext] for the table check.

### oeis-a056927.R1.H1.R1.H2 — Oppermann finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a056927.R1.H1.R1.H2
- Files: `math/oeis-a056927.R1.H1.R1.H2/A056927Subcase.lean`,
  `math/oeis-a056927.R1.H1.R1.H2/README.md`,
  `math/oeis-a056927.R1.H1.R1.H2/PR-body.md`

Entry 217 is an explicitly **non-progress** subcase of
H2 (even `m > 213`, a prime strictly between `m ^ 2`
and `(m + 1) ^ 2`): the conclusion for every even
`m ≤ 2000`, by an 894-entry witness table `(m, p)` in
six chunks, kernel-checked for entry validity (own
trial-division primality over the primes `≤ 2001`,
soundness and completeness proved) plus coverage over
`214 ≤ m ≤ 2000`. Even `m > 2000` and the full H2 are
untouched. Definitions are standard, with no custom
definitions besides H2 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a343460.R1.H2 — sixth/cube/pentagonal finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a343460.R1.H2
- Files: `math/oeis-a343460.R1.H2/A343460Subcase.lean`,
  `math/oeis-a343460.R1.H2/README.md`,
  `math/oeis-a343460.R1.H2/PR-body.md`

Entry 218 is an explicitly **non-progress** subcase of
H2 (`n > 300`, `n = x ^ 6 + y ^ 3 + z * (3 * z + 1) / 2 +
2 ^ k` with `0 < k`): three infinite families
(`n = 2 ^ k + 2`, `n = y ^ 3 + 9`, `n = 2 ^ k + 1`) plus
the finite range `300 < n ≤ 20000`, by a 19700-entry
witness table in ten chunks, kernel-checked for entry
validity plus interval coverage. `n > 20000` outside
the families and the full H2 are untouched. Definitions
are standard, with no custom definitions besides H2
itself. Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a271644.R1.H2.R1.H1 — four-squares finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a271644.R1.H2.R1.H1
- Files: `math/oeis-a271644.R1.H2.R1.H1/A271644Subcase.lean`,
  `math/oeis-a271644.R1.H2.R1.H1/README.md`,
  `math/oeis-a271644.R1.H2.R1.H1/PR-body.md`

Entry 219 is an explicitly **non-progress** subcase of
H1 (odd `n > 600` neither `2u^2 + v^2` nor `u^2 + 5v^2`
with `u > 0` implies `n = w^2 + x^2 + y^2 + z^2`,
`w > 0`, `IsSquare (w*x + 2*x*y + 2*y*z)`): three
infinite families of odd `n > 600` with the conclusion,
plus the conclusion for odd `600 < n ≤ 20000`
satisfying the hypothesis, by a 9700-entry certificate
table in ten chunks, kernel-checked for entry validity
plus coverage. Odd `n > 20000` outside the families and
the full H1 are untouched. Definitions are standard,
with no custom definitions besides H1 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`.

### oeis-a307981.R1.H2 — cubes and tetrahedral finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a307981.R1.H2
- Files: `math/oeis-a307981.R1.H2/A307981Subcase.lean`,
  `math/oeis-a307981.R1.H2/README.md`,
  `math/oeis-a307981.R1.H2/PR-body.md`

Entry 220 is an explicitly **non-progress** subcase of
H2 (`n > 200` implies `n = x^3 + 2y^3 + 3z^3 +
w(w+1)(w+2)/6`): three infinite families of `n > 200`
with the conclusion, plus the conclusion for
`200 < n ≤ 20000`, by a 19800-entry witness table in
ten chunks, kernel-checked for entry validity plus
coverage. `n > 20000` outside the families and the
full H2 are untouched. Definitions are standard, with
no custom definitions besides H2 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a234972.R1.H1 — Mersenne nonsquare criteria and finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a234972.R1.H1
- Files: `math/oeis-a234972.R1.H1/A234972Subcase.lean`,
  `math/oeis-a234972.R1.H1/README.md`,
  `math/oeis-a234972.R1.H1/PR-body.md`

Entry 221 is an explicitly **non-progress** subcase of
H1 (primes `q = 2r+1`, `r` prime, `7 < q`, `q % 7 ∉
{1,2,4}` imply some prime `p < q` with `2^p - 1`
nonsquare in `ZMod q`): the witnesses `p = 2, 3` never
work (`3` and `7` are always squares, by quadratic
reciprocity); structural criteria (`q` square in
`ZMod 31` gives `p = 5`, `q` square in `ZMod 127` gives
`p = 7`); and the conclusion for every such
`q ≤ 50000`, by kernel-checked Euler-criterion
witnesses `p ≤ 29` in ten chunks. `q > 50000` outside
the criteria and the full H1 are untouched. Definitions
are standard, with no custom definitions besides H1
itself. Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### mo-144208.R1.H4.R1.H2.R1.H1 — power-sum inequality, mod-32 reduction and finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-144208.R1.H4.R1.H2.R1.H1
- Files: `math/mo-144208.R1.H4.R1.H2.R1.H1/Mo144208Subcase.lean`,
  `math/mo-144208.R1.H4.R1.H2.R1.H1/README.md`,
  `math/mo-144208.R1.H4.R1.H2.R1.H1/PR-body.md`

Entry 222 is an explicitly **non-progress** subcase of
H1 (`4 ≤ b`, `b < c`, `c + 2 ≤ 2 * b`, `n % 8 = 5` imply
`(∑ k ∈ Icc 1 n, k) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c`):
modulo `32`, equality forces `c` odd and
(`n % 32 = 13`, `b % 8 = 4`) or (`n % 32 = 29`,
`b % 8 = 0`), so the inequality holds outside those
classes (exponent reduction and block sums in
`ZMod 32`, finite table kernel-checked); and the
inequality holds for `n ≤ 29`, `b ≤ 32` by a 64-entry
modular-certificate table (moduli `11, 13, 17`).
Surviving classes with larger `n`/`b` and the full H1
are untouched. Definitions are standard, with no
custom definitions besides H1 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### mo-314293.R1.H2 — three-square-sum representation, families and finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-314293.R1.H2
- Files: `math/mo-314293.R1.H2/Mo314293Subcase.lean`,
  `math/mo-314293.R1.H2/README.md`,
  `math/mo-314293.R1.H2/PR-body.md`

Entry 223 is an explicitly **non-progress** subcase of
H2 (`2543 < m`, `m % 8 = 7`, every divisor `d` of `m`
with `d % 8 = 1 ∨ d % 8 = 7` imply
`∃ x y z, (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 = 2 * m`):
three infinite families of `m > 2543` with `m % 8 = 7`
and explicit witnesses, and the conclusion for
`2543 < m ≤ 20000` under the divisor hypothesis by a
2182-entry certificate table in ten chunks (774
witnesses, 1408 hypothesis-violating divisors),
kernel-checked for validity and coverage. Values
`m > 20000` outside the families and the full H2 are
untouched. Definitions are standard, with no custom
definitions besides H2 itself. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a224363.R1.H2 — Oppermann-type prime between consecutive squares, finite range (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a224363.R1.H2
- Files: `math/oeis-a224363.R1.H2/A224363Subcase.lean`,
  `math/oeis-a224363.R1.H2/README.md`,
  `math/oeis-a224363.R1.H2/PR-body.md`

Entry 224 is an explicitly **non-progress** subcase of
H2 (`500 < n` imply `∃ p, p.Prime ∧ n ^ 2 < p ∧
p < (n + 1) ^ 2`): the conclusion for `500 < n ≤ 2000`
by a 1500-entry witness table in six chunks, own
trial-division primality soundness, kernel-checked
validity and coverage. Values `n > 2000` and the full
H2 are untouched. Definitions are standard, with no
custom definitions besides H2 itself. Crowding
unverified; handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a282459.R1.H1 — composite `m - 2^k` under residue conditions, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a282459.R1.H1
- Files: `math/oeis-a282459.R1.H1/A282459Subcase.lean`,
  `math/oeis-a282459.R1.H1/README.md`,
  `math/oeis-a282459.R1.H1/PR-body.md`

Entry 225 is an explicitly **non-progress** subcase of
H1 (`52 < n`, `m = 2 * n + 1` with `m % 15 = 0` and
restricted residues modulo `7, 11, 13, 17, 19`, imply
`∃ k > 0, 2 ^ k < m ∧ 1 < m - 2 ^ k ∧
¬ Nat.Prime (m - 2 ^ k)`): structural criteria when
`m % 11 ≠ 0` and `1035 < m`, or `m % 13 ≠ 0` and
`4109 < m`, or `m % 19 ≠ 0` and `262163 < m`
(`2` primitive modulo `11`, `13`, `19`), plus the
conclusion for `52 < n ≤ 20000` (only 40 satisfying
`n`, explicit witnesses, kernel-checked Boolean
coverage in ten chunks). The remaining case and the
full H1 are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a300708.R1.H2 — four squares with square conditions, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a300708.R1.H2
- Files: `math/oeis-a300708.R1.H2/A300708Subcase.lean`,
  `math/oeis-a300708.R1.H2/README.md`,
  `math/oeis-a300708.R1.H2/PR-body.md`

Entry 226 is an explicitly **non-progress** subcase of
H2 (`300 < n` implies `∃ x y z w : ℕ, z ≤ w ∧
n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
(IsSquare x ∨ IsSquare y) ∧ IsSquare ((x : ℤ) - y)`):
three infinite families (`n = 481 + 2 * t ^ 2`,
`n = 545 + 2 * t ^ 2`, `n = 2320 + t ^ 2`), plus the
conclusion for `300 < n ≤ 10000` (9700-entry witness
table in ten chunks, kernel-checked validity and
coverage, explicit root certificates). `n > 10000`
outside the families and the full H2 are untouched.
Definitions are standard. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a264904.R1.H2 — sum of two squares prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a264904.R1.H2
- Files: `math/oeis-a264904.R1.H2/A264904Subcase.lean`,
  `math/oeis-a264904.R1.H2/README.md`,
  `math/oeis-a264904.R1.H2/PR-body.md`

Entry 227 is an explicitly **non-progress** subcase of
H2 (odd `m > 1` implies `∃ x, 0 < x ∧ x < m - x ∧
(x ^ 2 + (m - x) ^ 2).Prime`): the conclusion for odd
`1 < m ≤ 10000` by a 4999-entry Lucas-certificate table
in ten chunks, kernel-checked validity and coverage;
elementary criteria `x = 1`, `x = 2` and the middle
witness; necessary conditions that the prime value is
`≡ 1 [MOD 4]` and `Nat.gcd x m = 1`. Odd `m > 10000`
outside the criteria and the full H2 are untouched.
Definitions are standard. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a064915.R1.H1.R1.H2 — prime plus four times prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a064915.R1.H1.R1.H2
- Files: `math/oeis-a064915.R1.H1.R1.H2/A064915Subcase.lean`,
  `math/oeis-a064915.R1.H1.R1.H2/README.md`,
  `math/oeis-a064915.R1.H1.R1.H2/PR-body.md`

Entry 228 is an explicitly **non-progress** subcase of
H2 (odd `n > 1410` implies `∃ p q, p.Prime ∧ q.Prime ∧
n = p + q * 2 ^ 2`): the conclusion for odd
`1410 < n ≤ 20000` by a 9295-entry witness table in
ten chunks, kernel-checked validity and coverage
(own trial-division primality); infinite families
`p = 3` and `p = 5` for prime `q ≥ 352`; criteria
`n - 8`, `n - 12`, `n - 20` prime; necessary
conditions `p` odd, `p ≠ 2`, `4 * q < n`,
`n % 4 = p % 4`. Odd `n > 20000` outside the
families/criteria and the full H2 are untouched.
Definitions are standard. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a230121.R1.H1 — triangular partition, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230121.R1.H1
- Files: `math/oeis-a230121.R1.H1/A230121Subcase.lean`,
  `math/oeis-a230121.R1.H1/README.md`,
  `math/oeis-a230121.R1.H1/PR-body.md`

Entry 229 is an explicitly **non-progress** subcase of
H1 (`n % 5 = 0`, `5 < n` implies `∃ x y z t, 0 < x ∧
x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧` triangular numbers of
`x, y, z` sum to that of `t`): the conclusion for
`5 < n ≤ 20000` by a 3999-entry witness table in ten
chunks, kernel-checked validity and coverage
(`x ≤ 28`); a `t = z + 1` criterion
`x*(x+3) + y*(y+3) = 2*n + 2`; necessary conditions
`z < t` and the odd-square identity. `n > 20000`
outside the criterion and the full H1 are untouched.
Definitions are standard. Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### Erdos11.erdos_11.variants.not_four_dvd.R1.H1 — squarefree plus power of two, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos11.erdos_11.variants.not_four_dvd.R1.H1
- Files: `math/Erdos11.erdos_11.variants.not_four_dvd.R1.H1/Erdos11Subcase.lean`,
  `math/Erdos11.erdos_11.variants.not_four_dvd.R1.H1/README.md`,
  `math/Erdos11.erdos_11.variants.not_four_dvd.R1.H1/PR-body.md`

Entry 230 is an explicitly **non-progress** subcase of
H1 (odd `n`, `1 < n` implies `∃ k l, Squarefree k ∧
n = k + 2 ^ l`): the conclusion for odd
`1 < n ≤ 20000` by a 9999-entry witness table in ten
chunks, kernel-checked validity and coverage
(`l ≤ 5`; squarefreeness certified by no prime
square `p * p`, `p ≤ 139`, dividing `k = n - 2^l`);
criteria `n - 2`/`n - 4`/`n - 8` squarefree; a
prime-plus-power-of-two family; necessary conditions
`k < n` and `l = 0` or `k` odd.  Odd `n > 20000`
outside the criteria/family and the full H1 are
untouched.  Definitions are standard.  Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a154800.R1.H2.R1.H3 — primes 6a+5, 6b+5, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a154800.R1.H2.R1.H3
- Files: `math/oeis-a154800.R1.H2.R1.H3/A154800Subcases.lean`,
  `math/oeis-a154800.R1.H2.R1.H3/README.md`,
  `math/oeis-a154800.R1.H2.R1.H3/PR-body.md`

Entry 231 is an explicitly **non-progress** subcase of
H3 (`334 ≤ k`, `6 * k + 1` not prime implies
`∃ a < b, a + b + 1 = k ∧ (6 * a + 5).Prime ∧
(6 * b + 5).Prime`): the conclusion for
`334 ≤ k ≤ 10000` by a 9667-entry witness table in
twenty chunks, kernel-checked validity and coverage
(`a ≤ 38`; primality by own trial division, primes
`≤ 347`); criteria `6 * k - 1`/`6 * k - 7`/`6 * k - 13`
prime; a family `k = b + 1` with `6 * b + 5` prime;
necessary conditions `(6 * a + 5) + (6 * b + 5) =
6 * k + 4` and `2 * a + 1 < k`.  `k > 10000` outside
the criteria/family and the full H3 are untouched.
Definitions are standard.  Crowding unverified;
handoffs/reviews not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib v4.33.1 pinned,
`lake env lean` exit 0, no `sorry`/`admit`/`native_decide`,
`#print axioms` standard only.

### oeis-a151819.R1.H2 — factorial sum not a square, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a151819.R1.H2
- Files: `math/oeis-a151819.R1.H2/A151819Subcases.lean`,
  `math/oeis-a151819.R1.H2/README.md`,
  `math/oeis-a151819.R1.H2/PR-body.md`

Entry 232 is an explicitly **non-progress**
subcase of H2 (`7 ≤ x < y` implies
`Nat.factorial x + Nat.factorial y` is not a
square): necessary conditions from a prime
`p` with `x < 2 * p`, `p ≤ x` (`y < 2 * p`,
product `(x+1) * ... * y ≡ -1 [MOD p]`); a
witness-prime criterion including the `v₂`
case; and the conclusion for `7 ≤ x ≤ 1000`,
all `y > x`, by a 994-entry table (6575
witness primes) in ten chunks, kernel-checked
validity and coverage, exceptional pair
`(10, 12)` modulo `11`.  `x > 1000` outside
the criteria and the full H2 are untouched.
Definitions are standard.  Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a059965.R1.H2.R1.H2 — ternary Goldbach form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a059965.R1.H2.R1.H2
- Files: `math/oeis-a059965.R1.H2.R1.H2/A059965Subcases.lean`,
  `math/oeis-a059965.R1.H2.R1.H2/README.md`,
  `math/oeis-a059965.R1.H2.R1.H2/PR-body.md`

Entry 233 is an explicitly **non-progress**
subcase of H2 (`400 < n` implies `n = p + q + r`
for primes `p q r`): the conclusion for
`400 < n ≤ 20000` by a 19600-entry witness
table (`p ∈ {2, 3}`, `q ≤ 173`) in twenty
chunks, kernel-checked validity and coverage,
primality by own trial division (primes
`≤ 149`, soundness proved); `n - 5`/`n - 7`/
`n - 10`/`n - 12` prime criteria; families
`n = r + 5`/`r + 7`/`r + 10`; necessary
bounds and parity (even `n > 6` forces a
prime `2`).  `n > 20000` outside the
criteria/families and the full H2 are
untouched.  Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.


### oeis-a321610.R1.H1 — prime sum-of-squares matching, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a321610.R1.H1
- Files: `math/oeis-a321610.R1.H1/A321610Subcases.lean`,
  `math/oeis-a321610.R1.H1/README.md`,
  `math/oeis-a321610.R1.H1/PR-body.md`

Entry 234 is an explicitly **non-progress**
subcase of H1 (`9 ≤ n` implies a permutation
`f` of `Fin (n / 2)` with
`(2i+1+2(n%2))^2 + (2(f i)+2)^2` prime for
every `i`): the conclusion for `9 ≤ n ≤ 200`
by a 192-entry matching table in ten chunks,
kernel-checked validity (permutation and
primality) and coverage, primality by own
trial division (primes `≤ 283`, soundness
proved); identity- and reversal-permutation
criteria; necessary conditions (witness value
`≡ 1 [MOD 4]`, at least `5`).  `n > 200`
outside the criteria and the full H1 are
untouched.  Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a085068.R2.H4 — floor-dynamics hitting time, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a085068.R2.H4
- Files: `math/oeis-a085068.R2.H4/A085068Subcases.lean`,
  `math/oeis-a085068.R2.H4/README.md`,
  `math/oeis-a085068.R2.H4/PR-body.md`

Entry 235 is an explicitly **non-progress**
subcase of H4 (`s % 3 ≠ 0` implies some
iterate of `f x = (4*x+2)/3` from `16*s+15`
is divisible by 3): the conclusion for
`s ≤ 20000` by a 13334-entry witness table
`(s, j)`, `j ≤ 24`, in twenty-one chunks,
kernel-checked validity and coverage;
criterion `s % 9 ∈ {1, 2}` gives `j = 1`;
shifted identity `f x + 2 = (4*(x+2))/3`;
necessary conditions (`j ≠ 0`, iterates
strictly increase, witness value at least
`16*s+15`).  `s > 20000` outside the
criterion and the full H4 are untouched.
Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a401805.R1.H2 — twin pair below a prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a401805.R1.H2
- Files: `math/oeis-a401805.R1.H2/A401805Subcases.lean`,
  `math/oeis-a401805.R1.H2/README.md`,
  `math/oeis-a401805.R1.H2/PR-body.md`

Entry 236 is an explicitly **non-progress**
subcase of H2 (prime `p % 6 = 1`,
`46807 < p`, implies a twin-prime pair
`p - (3m+1)(3m+2)`, `+2` for some `m`):
the conclusion for `p ≤ 200000` by a
6583-entry witness table `(p, m)`,
`m ≤ 134`, in twenty chunks, kernel-checked
validity and coverage (own trial division
primes `≤ 447`, soundness and completeness
proved); `m = 0/1` criteria; necessary
conditions (`9m^2 < p`, pair `≡ 5, 1
[MOD 6]`, lower member `≥ 5`).
`p > 200000` outside the criteria and the
full H2 are untouched.  Definitions are
standard.  Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA7918.conjecture2.R2.H2 — prime-counting lower bound, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA7918.conjecture2.R2.H2
- Files: `math/OeisA7918.conjecture2.R2.H2/A7918Subcases.lean`,
  `math/OeisA7918.conjecture2.R2.H2/README.md`,
  `math/OeisA7918.conjecture2.R2.H2/PR-body.md`

Entry 237 is an explicitly **non-progress**
subcase of H2 (`17 ≤ n` implies
`n / log n ≤ primeCounting n`, Rosser-type):
the conclusion for `n ≤ 100000` by 66
checkpoints carrying prime segments (9592
primes, own trial division primes `≤ 317`,
soundness proved, kernel-checked in 17
chunks) plus integer exp-bound checks
`(512*K)^512 ≤ m*(512*K-M)^512` giving
`M/K ≤ log m`; a checkpoint criterion;
necessary conditions (`n ≤ π n * log n`,
`7 ≤ π n`).  `n > 100000` outside the
criterion and the full H2 are untouched.
Definitions are standard.  Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-461569.R2.H1.R1.H1 — exponential Diophantine, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-461569.R2.H1.R1.H1
- Files: `math/mo-461569.R2.H1.R1.H1/Mo461569Subcases.lean`,
  `math/mo-461569.R2.H1.R1.H1/README.md`,
  `math/mo-461569.R2.H1.R1.H1/PR-body.md`

Entry 238 is an explicitly **non-progress**
subcase of H1 (`125167 < m`, `2 ≤ P, Q`
implies `(3m)^2 ≠ 10^P + 10^Q + 16`):
`P = Q` impossible for `m ≥ 2`; necessary
conditions (`m` even, `P, Q` not both even,
`m % 1000` in an 8-residue set); the
conclusion for `m ≤ 150000` by a 200-entry
candidate table in ten chunks,
kernel-checked validity and coverage.
`m > 150000` with `P ≠ Q` and the full H1
are untouched.  Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a230596.R2.H1 — prime-pair split, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230596.R2.H1
- Files: `math/oeis-a230596.R2.H1/A230596Subcases.lean`,
  `math/oeis-a230596.R2.H1/README.md`,
  `math/oeis-a230596.R2.H1/PR-body.md`

Entry 239 is an explicitly **non-progress**
subcase of H1 (`100 ≤ n`, `8n−15` and
`8n+17` prime implies a split
`n = x+y+z`, `0 < x ≤ y ≤ z`, `xyz`
triangular, `8x+1 = p²`, `p` prime,
`p ≠ 2`): the conclusion for
`100 ≤ n ≤ 20000` by a 415-entry witness
table (`p ≤ 13`), kernel-checked validity
and ten-chunk coverage; `x = 1`/`x = 3`
criteria; necessary conditions.
`n > 20000` outside the criteria and the
full H1 are untouched.  Definitions are
standard.  Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a393273.R1.H2 — prime-gap bound, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a393273.R1.H2
- Files: `math/oeis-a393273.R1.H2/A393273Subcases.lean`,
  `math/oeis-a393273.R1.H2/README.md`,
  `math/oeis-a393273.R1.H2/PR-body.md`

Entry 240 is an explicitly **non-progress**
subcase of H2 (`128 ≤ n`, `j ≤ n` implies
`(nth prime (j+2) − nth prime (j+1))/2 ≤
n / sqrt (sqrt n)`): the conclusion for
`128 ≤ n ≤ 10000` by a certified list of
the first 10003 primes (segment
completeness, adjacent gaps `≤ 72`,
`nth` = list entry by induction); a
gap-`≤ 84` criterion for `n ≥ 128`;
necessary conditions. `n > 10000` outside
the criterion and the full H2 are
untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mse-2751545.R1.H2 — square plus twice prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mse-2751545.R1.H2
- Files: `math/mse-2751545.R1.H2/Mse2751545Subcases.lean`,
  `math/mse-2751545.R1.H2/README.md`,
  `math/mse-2751545.R1.H2/PR-body.md`

Entry 241 is an explicitly **non-progress**
subcase of H2 (`3000 < n` implies
`8n + 6 = a² + 2p` with `p` prime): the
conclusion for `3000 < n ≤ 10000` by a
7000-entry witness table (`a = 2b`,
`p = 4n + 3 − 2b²`, fourteen chunks,
kernel-checked); a `4n + 3 = p + 2b²`
criterion with `4n + 3`/`4n + 1`/`4n − 5`
prime corollaries; necessary conditions
(`a` even, `a² < 8n + 6`, `p` odd).
`n > 10000` outside the criterion and the
full H2 are untouched. Definitions are
standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a065382.R1.H2 — prime between triangular numbers, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a065382.R1.H2
- Files: `math/oeis-a065382.R1.H2/A065382Subcases.lean`,
  `math/oeis-a065382.R1.H2/README.md`,
  `math/oeis-a065382.R1.H2/PR-body.md`

Entry 242 is an explicitly **non-progress**
subcase of H2 (`250 < n` implies a prime
`p` with `T_n < p ≤ T_{n+1}`): the conclusion
for `250 < n ≤ 10000` by a 9750-entry
Lucas-certificate table (twenty chunks,
kernel-checked; witnesses with `p − 1`
5000-smooth); `T_{n+1}`-prime and
`T_n + 1`-prime criteria; necessary
conditions (`p` odd, `p ≤ T_n + n + 1`).
`n > 10000` outside the criteria and the
full H2 are untouched. Definitions are
standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a347865.R1.H2 — fourth powers plus restricted remainder, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a347865.R1.H2
- Files: `math/oeis-a347865.R1.H2/A347865Subcases.lean`,
  `math/oeis-a347865.R1.H2/README.md`,
  `math/oeis-a347865.R1.H2/PR-body.md`

Entry 243 is an explicitly **non-progress**
subcase of H2 (odd `n` as `y^4 + 3z^4 + r`
with every prime factor `p ≡ 5, 7 [MOD 8]`
of `r` having even exponent): the conclusion
for odd `n ≤ 20000` by a 10000-entry
certificate table (twenty chunks of 500,
kernel-checked; `r = (prod L) * b^2` with
`L` allowed primes); a square-remainder
criterion and families `n = 1 + 4t^2`,
`n = 3 + 4t^2`; necessary conditions.
Odd `n > 20000` outside the
criterion/families and the full H2 are
untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a213523.R1.H2 — three squares with congruence conditions, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a213523.R1.H2
- Files: `math/oeis-a213523.R1.H2/A213523Subcases.lean`,
  `math/oeis-a213523.R1.H2/README.md`,
  `math/oeis-a213523.R1.H2/PR-body.md`

Entry 244 is an explicitly **non-progress**
subcase of H2 (`n > 273118` gives
`40n + 27 = x^2 + y^2 + z^2` with
`x, y, z ≥ -3`, each `≡ 7 [MOD 10]`): the
conclusion for `273118 < n ≤ 293118` by a
20000-entry certificate table (forty chunks
of 500, kernel-checked); families
`n = 5t^2 - 3t` and `n = 10s^2 - 3s`;
endpoint criterion and necessary
conditions. `n > 293118` outside the
families/criterion and the full H2 are
untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a078611.R2.H1 — symmetric prime pairs, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a078611.R2.H1
- Files: `math/oeis-a078611.R2.H1/A078611Subcases.lean`,
  `math/oeis-a078611.R2.H1/README.md`,
  `math/oeis-a078611.R2.H1/PR-body.md`

Entry 245 is an explicitly **non-progress**
subcase of H1 (prime `p > 300`, `p % 4 = 1`,
gives `0 < k < p` with `p - k` and `p + k`
both prime): the conclusion for `p ≤ 20000`
by a 19700-entry certificate table (forty
chunks of at most 500, kernel-checked,
witness `k ≤ 486`); criteria `p - 6, p + 6`
and `p - 12, p + 12` prime; necessary `k`
even and `k ≤ p - 3`. `p > 20000` outside
the criteria and the full H1 are untouched.
Definitions are standard. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a005843.R2.H2.R2.H1 — minFac cube, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a005843.R2.H2.R2.H1
- Files: `math/oeis-a005843.R2.H2.R2.H1/A005843Subcases.lean`,
  `math/oeis-a005843.R2.H2.R2.H1/README.md`,
  `math/oeis-a005843.R2.H2.R2.H1/PR-body.md`

Entry 246 is an explicitly **non-progress**
subcase of H1 (`51 < n` gives a prime `p ≤ n`
with `2 * n < (2 * n - p).minFac ^ 3`): the
conclusion for `n ≤ 10000` by a 9949-entry
certificate table (twenty chunks of at most
500, kernel-checked, witness `p ≤ 173`,
`2 * n - p` prime); criterion `2 * n - p`
prime with cube exceeding `2 * n`; necessary
conditions `1 < 2 * n - p`, every prime
divisor `q` of `2 * n - p` has `2 * n < q ^ 3`,
and `p` odd gives `2 * n - p` odd.
`n > 10000` outside the criterion and the
full H1 are untouched. Definitions are
standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a350021.R2.H1 — fourth-power representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a350021.R2.H1
- Files: `math/oeis-a350021.R2.H1/A350021Subcases.lean`,
  `math/oeis-a350021.R2.H1/README.md`,
  `math/oeis-a350021.R2.H1/PR-body.md`

Entry 247 is an explicitly **non-progress**
subcase of H1 (`0 < n`, `¬ 4 ∣ n` gives
`w z s k` with `2 ^ k ≤ s` and
`2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 +
2 * z ^ 2`): the conclusion for `n ≤ 20000`
by a 20000-entry certificate table (forty
chunks of 500, kernel-checked); families
`n = z ^ 2 + 4` (odd `z`) and `n = z ^ 2 + 5`
(even `z`); criteria `n = z ^ 2 + 4` /
`n = z ^ 2 + 5`; necessary conditions
`w ^ 4 ≤ n`, `z ^ 2 ≤ n`, `s ^ 2 ≤ 2 * n`,
`(2 ^ k) ^ 2 ≤ 2 * n`, `1 ≤ k → Even s`.
`n > 20000` outside the families/criteria and
the full H1 are untouched. Definitions are
standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA234809.conjecture.R1.H2.R2.H1 — prime-pair representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA234809.conjecture.R1.H2.R2.H1
- Files: `math/OeisA234809.conjecture.R1.H2.R2.H1/A234809Subcases.lean`,
  `math/OeisA234809.conjecture.R1.H2.R2.H1/README.md`,
  `math/OeisA234809.conjecture.R1.H2.R2.H1/PR-body.md`

Entry 248 is an explicitly **non-progress**
subcase of H1 (even `4000 < n` gives `m > 0`
with `m ^ 2 / 2 ≤ n`, `n - (2 * m - 1)` prime
and `4 * m - 1` prime): the conclusion for
even `n ≤ 20000` by a 16000-entry certificate
table (thirty-two chunks of 500, kernel-checked);
families `n = p + 3` / `n = p + 5` for odd
prime `p`; a criterion; necessary conditions
`m ^ 2 ≤ 2 * n + 1`, `2 * m - 1 < n`,
`(4 * m - 1) % 4 = 3`, `n - (2 * m - 1)` odd.
Even `n > 20000` outside the families/criterion
and the full H1 are untouched. Definitions are
standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a083382.R1.H2.R1.H2 — prime between multiples, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a083382.R1.H2.R1.H2
- Files: `math/oeis-a083382.R1.H2.R1.H2/A083382Subcases.lean`,
  `math/oeis-a083382.R1.H2.R1.H2/README.md`,
  `math/oeis-a083382.R1.H2.R1.H2/PR-body.md`

Entry 249 is an explicitly **non-progress**
subcase of H2 (`60 < n`, `2 ≤ row < n` gives a
prime in `(row * n, (row + 1) * n]`), chosen under
an easy-problem steer: the conclusion for
`60 < n ≤ 150`, all rows, by a 90-entry certificate
table (nine chunks, kernel-checked); endpoint
criteria; necessary conditions (witness odd).
`n > 150` outside the criteria and the full H2 are
untouched. Definitions are standard. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a256855.R1.H2 — pentagonal representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a256855.R1.H2
- Files: `math/oeis-a256855.R1.H2/A256855Subcases.lean`,
  `math/oeis-a256855.R1.H2/README.md`,
  `math/oeis-a256855.R1.H2/PR-body.md`

Entry 250 is an explicitly **non-progress**
subcase of H2 (every `n` is
`x(3x-1)/2 + y(3y-1) + z(3z+1)/2`), chosen under
an easy-problem steer: the conclusion for
`n ≤ 5000` by a 5001-entry certificate table
(twenty-one chunks, kernel-checked); pentagonal
criteria; necessary conditions. `n > 5000`
outside the criteria and the full H2 are
untouched. Definitions are standard. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Brocard.brocard_conjecture.R1.H1 — prime between x^2 and x(x+1), subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Brocard.brocard_conjecture.R1.H1
- Files: `math/Brocard.brocard_conjecture.R1.H1/BrocardH1Subcases.lean`,
  `math/Brocard.brocard_conjecture.R1.H1/README.md`,
  `math/Brocard.brocard_conjecture.R1.H1/PR-body.md`

Entry 251 is an explicitly **non-progress**
subcase of H1 (prime `p`, `x^2 < p < x*(x+1)` for
`x ≥ 2`), chosen under an easy-problem steer:
the conclusion for `2 ≤ x ≤ 500` by a 499-entry
witness table (two chunks, kernel-checked, own
trial-division primality); criteria; necessary
conditions. `x > 500` outside the criteria and
the full H1 are untouched. Definitions are
standard. Crowding unverified; handoffs/reviews
not read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a232891.R1.H2 — n·nthPrime(n−1)+1 not an odd prime power, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a232891.R1.H2
- Files: `math/oeis-a232891.R1.H2/A232891Subcases.lean`,
  `math/oeis-a232891.R1.H2/README.md`,
  `math/oeis-a232891.R1.H2/PR-body.md`

Entry 252 is an explicitly **non-progress**
subcase of H2 (`n * Nat.nth Nat.Prime (n - 1) + 1
≠ x ^ q` for `n > 0`, prime `q ≠ 2`), chosen
under an easy-problem steer: the conclusion for
`1 ≤ n ≤ 200` by a certified first-200-prime list
and a 200-entry floor-root certificate table (two
chunks, kernel-checked, own trial-division
primality); criterion; necessary conditions.
`n > 200` outside the criterion and the full H2
are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mse-1803721.R1.H2 — n² ∤ 3ⁿ+2ⁿ+1 under small-factor hypotheses, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mse-1803721.R1.H2
- Files: `math/mse-1803721.R1.H2/Mse1803721Subcases.lean`,
  `math/mse-1803721.R1.H2/README.md`,
  `math/mse-1803721.R1.H2/PR-body.md`

Entry 253 is an explicitly **non-progress**
subcase of H2 (`¬ n ^ 2 ∣ 3 ^ n + 2 ^ n + 1` for
odd `n > 1`, `9 ∤ n`, not a prime power, no prime
factor in `[5, 128)`), chosen under an
easy-problem steer: the conclusion for `n ≤ 2000`
by eight kernel-checked powmod-checker chunks of
250; prime-divisor criterion; necessary
conditions. `n > 2000` outside the criterion and
the full H2 are untouched. Definitions are
standard. Crowding unverified; handoffs/reviews
not read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a219026.R1.H1 — prime p with 2n−p and 2n+p−2 prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a219026.R1.H1
- Files: `math/oeis-a219026.R1.H1/A219026Subcases.lean`,
  `math/oeis-a219026.R1.H1/README.md`,
  `math/oeis-a219026.R1.H1/PR-body.md`

Entry 254 is an explicitly **non-progress**
subcase of H1 (odd `n > 150` has a prime `p ≤ n`
with `2*n - p` and `2*n + p - 2` prime), chosen
under an easy-problem steer: the conclusion for
odd `n ≤ 5000` by a 4850-entry certificate table
in twenty chunks of at most 250, kernel-checked;
`p = 3`/`p = 5` criteria; necessary conditions.
`n > 5000` outside the criteria and the full H1
are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a230494.R1.H1 — 2y²−1 = b^k forces y = 78, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230494.R1.H1
- Files: `math/oeis-a230494.R1.H1/A230494Subcases.lean`,
  `math/oeis-a230494.R1.H1/README.md`,
  `math/oeis-a230494.R1.H1/PR-body.md`

Entry 255 is an explicitly **non-progress**
subcase of H1 (`1 < y`, `b` prime, `3 ≤ k`,
`2*y^2-1 = b^k` implies `y = 78`), chosen under
an easy-problem steer: the conclusion for
`y ≤ 5000` by a 4999-entry cube-bound/`p^4`
certificate table in twenty chunks of at most
250, kernel-checked; instance `y = 78`, `b = 23`,
`k = 3`; necessary conditions. `y > 5000` and the
full H1 are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### SternPrime.isSternPrime_iff.R1.H1.R2.H2 — prime minus 18b² prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/SternPrime.isSternPrime_iff.R1.H1.R2.H2
- Files: `math/SternPrime.isSternPrime_iff.R1.H1.R2.H2/SternPrimeStepSubcases.lean`,
  `math/SternPrime.isSternPrime_iff.R1.H1.R2.H2/README.md`,
  `math/SternPrime.isSternPrime_iff.R1.H1.R2.H2/PR-body.md`

Entry 256 is an explicitly **non-progress**
subcase of H2 (prime `q > 1493`, `q % 3 = 2`,
excluded forms, implies `b > 0` with
`(18*b^2) % 5 ≠ q % 5` and `q - 18*b^2` prime),
chosen under an easy-problem steer: conclusion
for `q ≤ 5000` by a 3507-entry certificate table
in fifteen chunks of at most 250, kernel-checked;
criteria `b = 1, 2`; necessary conditions.
`q > 5000` and the full H2 are untouched.
Definitions are standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a352627.R1.H2.R1.H2.R1.H2 — quartic-form representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a352627.R1.H2.R1.H2.R1.H2
- Files: `math/oeis-a352627.R1.H2.R1.H2.R1.H2/A352627Subcases.lean`,
  `math/oeis-a352627.R1.H2.R1.H2.R1.H2/README.md`,
  `math/oeis-a352627.R1.H2.R1.H2.R1.H2/PR-body.md`

Entry 257 is an explicitly **non-progress**
subcase of H2 (`2150 < n`, `n % 4 = 2` implies
`a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n`),
chosen under an easy-problem steer: conclusion
for `n ≤ 10000` by a 7850-entry certificate table
in thirty-two chunks of at most 250,
kernel-checked; infinite family `n = 4*t^2 + 6`;
criteria; necessary conditions. `n > 10000` and
the full H2 are untouched. Definitions are
standard. Crowding unverified; handoffs/reviews
not read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a257230.R1.H1 — primes straddling a square, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a257230.R1.H1
- Files: `math/oeis-a257230.R1.H1/A257230Subcases.lean`,
  `math/oeis-a257230.R1.H1/README.md`,
  `math/oeis-a257230.R1.H1/PR-body.md`

Entry 258 is an explicitly **non-progress**
subcase of H1 (`12 ≤ k` implies primes
`p < k^2 < q` with `q - p < k`), chosen under
an easy-problem steer: conclusion for
`k ≤ 500` by a 489-entry certificate table in
two chunks of at most 250, kernel-checked;
criteria; necessary conditions. `k > 500` and
the full H1 are untouched. Definitions are
standard. Crowding unverified; handoffs/reviews
not read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-80690.R1.H2 — Erdős–Straus form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-80690.R1.H2
- Files: `math/mo-80690.R1.H2/Mo80690Subcases.lean`,
  `math/mo-80690.R1.H2/README.md`,
  `math/mo-80690.R1.H2/PR-body.md`

Entry 259 is an explicitly **non-progress**
subcase of H2 (`10000 < n` implies positive
`x y z` with `4 / n = 1 / x + 1 / y + 1 / z`),
chosen under an easy-problem steer: conclusion
for `n ≤ 15000` by a 5000-entry witness table in
twenty chunks of 250, kernel-checked; even and
`3t+2` families; necessary conditions.
`n > 15000` outside the families and the full H2
are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a343387.R1.H2 — square plus half-square plus eighth-fourth-power, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a343387.R1.H2
- Files: `math/oeis-a343387.R1.H2/A343387Subcases.lean`,
  `math/oeis-a343387.R1.H2/README.md`,
  `math/oeis-a343387.R1.H2/PR-body.md`

Entry 260 is an explicitly **non-progress**
subcase of H2 (`300 < n` implies
`x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n` with
`0 < y`, `0 < z`), chosen under an
easy-problem steer: conclusion for `n ≤ 10000`
by a 9700-entry witness table in thirty-nine
chunks of at most 250, kernel-checked;
`t ^ 2` and `t ^ 2 + 4` families; necessary
conditions. `n > 10000` outside the families
and the full H2 are untouched. Definitions
are standard. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a219923.R1.H2.R1.H2 — twin-prime centre plus prime value, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a219923.R1.H2.R1.H2
- Files: `math/oeis-a219923.R1.H2.R1.H2/A219923Subcases.lean`,
  `math/oeis-a219923.R1.H2.R1.H2/README.md`,
  `math/oeis-a219923.R1.H2.R1.H2/PR-body.md`

Entry 261 is an explicitly **non-progress**
subcase of H2 (`1773 < n` implies `n = x + y`
with `x - 1`, `x + 1` and `2 * x * y + 1`
prime), chosen under an easy-problem steer:
conclusion for `n ≤ 5000` by a 3227-entry
Lucas/trial-division certificate table in
thirteen chunks of at most 250, kernel-checked;
`x = 4`/`x = 6` criteria; necessary conditions.
`n > 5000` outside the criteria and the full H2
are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a059998.R2.H2.R1.H2 — ternary Goldbach form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a059998.R2.H2.R1.H2
- Files: `math/oeis-a059998.R2.H2.R1.H2/A059998Subcases.lean`,
  `math/oeis-a059998.R2.H2.R1.H2/README.md`,
  `math/oeis-a059998.R2.H2.R1.H2/PR-body.md`

Entry 262 is an explicitly **non-progress**
subcase of H2 (`18155 < n` implies `n` is a sum
of three primes), chosen under an easy-problem
steer: conclusion for `n ≤ 25000` by a
6845-entry witness table in twenty-eight chunks
of at most 250, kernel-checked; criteria,
families and necessary conditions. `n > 25000`
outside the criteria/families and the full H2
are untouched. Definitions are standard.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Erdos931.erdos_931.R1.H1.R1.H2 — prime factors of interval products, full proof (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos931.erdos_931.R1.H1.R1.H2
- Files: `math/Erdos931.erdos_931.R1.H1.R1.H2/Erdos931Full.lean`,
  `math/Erdos931.erdos_931.R1.H1.R1.H2/README.md`,
  `math/Erdos931.erdos_931.R1.H1.R1.H2/PR-body.md`

Entry 263 is a **full proof** of exact H2
(genuine progress), chosen under an easy-problem
steer: hypotheses force `(n₂, k₂) = (7, 3)` and
seven `(n₁, k₁)` pairs; interval cases plus
kernel computation give equal prime-factor sets
`{2, 3, 5}`. Definitions are standard.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a081515.R1.H2.R1.H2 — prime near triangular number, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a081515.R1.H2.R1.H2
- Files: `math/oeis-a081515.R1.H2.R1.H2/A081515Subcases.lean`,
  `math/oeis-a081515.R1.H2.R1.H2/README.md`,
  `math/oeis-a081515.R1.H2.R1.H2/PR-body.md`

Entry 264 is **explicitly non-progress**: H2
conclusion for `220 < n <= 5000` by a 4780-entry
Lucas-certificate table in twenty chunks of at
most 250, kernel-checked validity and coverage,
plus endpoint criteria and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a047949.R3.H3 — symmetric prime pair, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a047949.R3.H3
- Files: `math/oeis-a047949.R3.H3/A047949Subcases.lean`,
  `math/oeis-a047949.R3.H3/README.md`,
  `math/oeis-a047949.R3.H3/PR-body.md`

Entry 265 is **explicitly non-progress**: H3
conclusion for odd `20000 < n <= 25000` by a
5000-entry witness table in twenty chunks of
250, kernel-checked validity and coverage,
plus criteria and necessary conditions.
Full H3 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1 — prime pair, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1
- Files: `math/UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1/UntouchableSubcases.lean`,
  `math/UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1/README.md`,
  `math/UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R2.H1/PR-body.md`

Entry 266 is **explicitly non-progress**: H1
conclusion for `129 <= m <= 5128`, `m % 4 = 1`
by a 5000-entry witness table in twenty chunks
of 250, kernel-checked validity and coverage,
plus criteria and necessary conditions.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a181715.R1.H1 — Cunningham chain, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a181715.R1.H1
- Files: `math/oeis-a181715.R1.H1/A181715Subcases.lean`,
  `math/oeis-a181715.R1.H1/README.md`,
  `math/oeis-a181715.R1.H1/PR-body.md`

Entry 267 is **explicitly non-progress**:
conclusion for `L <= 7` with explicit witness
`p = 16651` (seven chain primes), plus
necessary conditions and the recurrence.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a308376.R2.H1 — inverse pair, square sum, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a308376.R2.H1
- Files: `math/oeis-a308376.R2.H1/A308376Subcases.lean`,
  `math/oeis-a308376.R2.H1/README.md`,
  `math/oeis-a308376.R2.H1/PR-body.md`

Entry 268 is **explicitly non-progress**:
conclusion for primes `p <= 5000` outside
`{2,5,7,11,43,79}` by a 4999-entry certificate
table, plus criteria and necessary conditions.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mse-4571438.R1.H2 — odd-prime decomposition, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mse-4571438.R1.H2
- Files: `math/mse-4571438.R1.H2/Mse4571438Subcases.lean`,
  `math/mse-4571438.R1.H2/README.md`,
  `math/mse-4571438.R1.H2/PR-body.md`

Entry 269 is **explicitly non-progress**:
conclusion for primes `30000 < q ≤ 35000` by a
5000-entry certificate table, plus criteria and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a333512.R1.H1 — four-base palindromes, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a333512.R1.H1
- Files: `math/oeis-a333512.R1.H1/OeisA333512Subcases.lean`,
  `math/oeis-a333512.R1.H1/README.md`,
  `math/oeis-a333512.R1.H1/PR-body.md`

Entry 270 is **explicitly non-progress**:
conclusion for prime `n ≤ 5000` by a
5000-entry certificate table, plus criterion
and necessary bounds. Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-331984.R2.H2 — Goldbach form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-331984.R2.H2
- Files: `math/mo-331984.R2.H2/Mo331984Subcases.lean`,
  `math/mo-331984.R2.H2/README.md`,
  `math/mo-331984.R2.H2/PR-body.md`

Entry 271 is **explicitly non-progress**:
conclusion for `16384 ≤ idx ≤ 21383` by a
5000-entry witness table, plus criteria and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a338103.R1.H2 — four squares, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a338103.R1.H2
- Files: `math/oeis-a338103.R1.H2/A338103Subcases.lean`,
  `math/oeis-a338103.R1.H2/README.md`,
  `math/oeis-a338103.R1.H2/PR-body.md`

Entry 272 is **explicitly non-progress**:
representations for `4628 ≤ n ≤ 10000` with
`n % 8 ≠ 0, 2` by a 5373-entry witness table,
plus a family and necessary conditions. Full
H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a008621.R1.H2 — primes either side of n², subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a008621.R1.H2
- Files: `math/oeis-a008621.R1.H2/A008621Subcases.lean`,
  `math/oeis-a008621.R1.H2/README.md`,
  `math/oeis-a008621.R1.H2/PR-body.md`

Entry 273 is **explicitly non-progress**:
primes between `n*(n-1)`, `n^2`, `n*(n+1)` for
`300 < n ≤ 500` by a 200-entry witness table,
plus criteria and necessary conditions. Full
H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Dickson.infinite_cousin_primes.R1.H2 — cousin-prime pairs, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Dickson.infinite_cousin_primes.R1.H2
- Files: `math/Dickson.infinite_cousin_primes.R1.H2/DicksonCousinSubcases.lean`,
  `math/Dickson.infinite_cousin_primes.R1.H2/README.md`,
  `math/Dickson.infinite_cousin_primes.R1.H2/PR-body.md`

Entry 274 is **explicitly non-progress**:
cousin-prime pair `6 * k + 1`, `6 * k + 5` with
`k ≥ N` for `N ≤ 2000` by a 2001-entry witness
table, plus criteria and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a350857.R1.H2 — fourth-power representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a350857.R1.H2
- Files: `math/oeis-a350857.R1.H2/A350857Subcases.lean`,
  `math/oeis-a350857.R1.H2/README.md`,
  `math/oeis-a350857.R1.H2/PR-body.md`

Entry 275 is **explicitly non-progress**:
representation `n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2`
with `IsSquare w ∨ IsSquare x` for odd
`n ≤ 10000`, `n ≠ 95, 255`, by a 10000-entry
witness table, plus a family and necessary
bounds. Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a350088.R1.H3 — fourth-power representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a350088.R1.H3
- Files: `math/oeis-a350088.R1.H3/A350088Subcases.lean`,
  `math/oeis-a350088.R1.H3/README.md`,
  `math/oeis-a350088.R1.H3/PR-body.md`

Entry 276 is **explicitly non-progress**:
representation
`n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4`
(`c = 7` or `11`, parity condition) for
`128 < n ≤ 5000`, `n % 16 ≠ 0`, non-square `n`, by
a 9744-entry witness table, plus families and
necessary bounds. Full H3 untouched. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA109908.conjecture.R1.H3 — pronic prime witness, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA109908.conjecture.R1.H3
- Files: `math/OeisA109908.conjecture.R1.H3/A109908Subcases.lean`,
  `math/OeisA109908.conjecture.R1.H3/README.md`,
  `math/OeisA109908.conjecture.R1.H3/PR-body.md`

Entry 277 is **explicitly non-progress**:
witness `u < t`, prime `p` with
`p + 1 + u * (u + 1) = t * (t + 1)` under the
stated non-primality hypotheses, for `t ≤ 5000`,
by a 4999-entry certificate table (Lucas prime
certificates), plus criteria and necessary
bounds. Full H3 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a339817.R1.H2 — totient divisibility, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a339817.R1.H2
- Files: `math/oeis-a339817.R1.H2/A339817Subcases.lean`,
  `math/oeis-a339817.R1.H2/README.md`,
  `math/oeis-a339817.R1.H2/PR-body.md`

Entry 278 is **explicitly non-progress**:
`y * Nat.totient n ≠ n - 1` for composite
squarefree `1 < n ≤ 5000`, by a 4999-entry
certificate table (prime-divisor modulus test,
five Carmichael exceptions handled directly),
plus prime case and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a283273.R1.H2.R1.H2 — three squares with linear form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a283273.R1.H2.R1.H2
- Files: `math/oeis-a283273.R1.H2.R1.H2/A283273Subcases.lean`,
  `math/oeis-a283273.R1.H2.R1.H2/README.md`,
  `math/oeis-a283273.R1.H2.R1.H2/PR-body.md`

Entry 279 is **explicitly non-progress**:
`n = x^2+y^2+z^2` with `x+2y+3z` a square or
twice a square, for `300 < n ≤ 10000`,
`n % 8 = 2 ∨ n % 8 = 6`, by a 9700-entry
witness table, plus an infinite family and
necessary bounds. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a308416.R1.H2 — prime with 2p+m square, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a308416.R1.H2
- Files: `math/oeis-a308416.R1.H2/A308416Subcases.lean`,
  `math/oeis-a308416.R1.H2/README.md`,
  `math/oeis-a308416.R1.H2/PR-body.md`

Entry 280 is **explicitly non-progress**:
prime `p` with `2p+m` a square for
`m ≤ 10000`, `m % 4 = 3`, by a 10001-entry
witness table, plus an infinite family and
necessary conditions. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a271714.R1.H2 — four squares, square linear form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a271714.R1.H2
- Files: `math/oeis-a271714.R1.H2/A271714Subcases.lean`,
  `math/oeis-a271714.R1.H2/README.md`,
  `math/oeis-a271714.R1.H2/PR-body.md`

Entry 281 is **explicitly non-progress**:
four-squares representation with square
`(10w+5x)^2 + (12y+36z)^2` for
`300 < n ≤ 10000`, by a 9700-entry witness
table, plus a criterion, an infinite family
and necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a230230.R1.H2 — prime quadruple p+q=2n, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230230.R1.H2
- Files: `math/oeis-a230230.R1.H2/A230230Subcases.lean`,
  `math/oeis-a230230.R1.H2/README.md`,
  `math/oeis-a230230.R1.H2/PR-body.md`

Entry 282 is **explicitly non-progress**:
primes `p q` with `p + q = 2n`, `3p - 10` and
`3q + 10` prime for `1003 < n ≤ 3000`, by a
1997-entry witness table, plus a criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a074987.R1.H2.R1.H2.R1.H1 — totient witness, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a074987.R1.H2.R1.H2.R1.H1
- Files: `math/oeis-a074987.R1.H2.R1.H2.R1.H1/A074987Subcases.lean`,
  `math/oeis-a074987.R1.H2.R1.H2.R1.H1/README.md`,
  `math/oeis-a074987.R1.H2.R1.H2.R1.H1/PR-body.md`

Entry 283 is **explicitly non-progress**:
totient witness `m ≠ n`, `m ≤ 2n` under the
stated divisibility hypotheses plus
`¬ 2197 ∣ n` and `¬ 157 ∣ n`, by the swap
`169u ↦ 157u`, plus a criterion, necessary
conditions and a non-vacuous example.
Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a387947.R2.H1 — factor/prime witness, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a387947.R2.H1
- Files: `math/oeis-a387947.R2.H1/A387947Subcases.lean`,
  `math/oeis-a387947.R2.H1/README.md`,
  `math/oeis-a387947.R2.H1/PR-body.md`

Entry 284 is **explicitly non-progress**:
conclusion for `100 < n ≤ 5000` under the
stated hypotheses by a 5001-entry certificate
table in chunks of at most 250, kernel-checked
validity and coverage, plus criterion and
necessary conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Erdos49.erdos_49.variants.primes_maximal.R2.H1 — prime between totient(p²) and p², subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos49.erdos_49.variants.primes_maximal.R2.H1
- Files: `math/Erdos49.erdos_49.variants.primes_maximal.R2.H1/Erdos49Subcases.lean`,
  `math/Erdos49.erdos_49.variants.primes_maximal.R2.H1/README.md`,
  `math/Erdos49.erdos_49.variants.primes_maximal.R2.H1/PR-body.md`

Entry 285 is **explicitly non-progress**:
conclusion for prime `p ≤ 1000` by a 1001-entry
certificate table in chunks of at most 100,
kernel-checked validity and coverage, plus
criteria and necessary conditions. Full H1
untouched. Crowding unverified; handoffs/reviews
not read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA262824.conjecture_4.R1.H2.R1.H2 — square plus cubes/fourth-power representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA262824.conjecture_4.R1.H2.R1.H2
- Files: `math/OeisA262824.conjecture_4.R1.H2.R1.H2/OeisA262824Subcases.lean`,
  `math/OeisA262824.conjecture_4.R1.H2.R1.H2/README.md`,
  `math/OeisA262824.conjecture_4.R1.H2.R1.H2/PR-body.md`

Entry 286 is **explicitly non-progress**:
conclusion for `5149 < n ≤ 10149` by a 5000-entry
witness table in chunks of 250, kernel-checked
validity and coverage, plus family and necessary
bounds. Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA262781.conjecture_2.R2.H2 — three primes with square-plus-totient representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA262781.conjecture_2.R2.H2
- Files: `math/OeisA262781.conjecture_2.R2.H2/OeisA262781Subcases.lean`,
  `math/OeisA262781.conjecture_2.R2.H2/README.md`,
  `math/OeisA262781.conjecture_2.R2.H2/PR-body.md`

Entry 287 is **explicitly non-progress**:
conclusion for `5948 < n ≤ 10948` by a 5000-entry
witness table in chunks of 250, kernel-checked
validity and coverage, own trial-division
primality, plus criterion and necessary bounds.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a329931.R2.H1.R1.H2 — prime between n³−n and n³, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a329931.R2.H1.R1.H2
- Files: `math/oeis-a329931.R2.H1.R1.H2/OeisA329931Subcases.lean`,
  `math/oeis-a329931.R2.H1.R1.H2/README.md`,
  `math/oeis-a329931.R2.H1.R1.H2/PR-body.md`

Entry 288 is **explicitly non-progress**:
conclusion for `15 ≤ n ≤ 50` by a 36-entry
witness table in chunks of 9, kernel-checked
validity and coverage, own trial-division
primality, plus criterion and necessary
conditions. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a006521.R1.H1 — Wieferich prime divisor, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a006521.R1.H1
- Files: `math/oeis-a006521.R1.H1/OeisA006521Subcases.lean`,
  `math/oeis-a006521.R1.H1/README.md`,
  `math/oeis-a006521.R1.H1/PR-body.md`

Entry 289 is **explicitly non-progress**:
conclusion for `10000 < p ≤ 20000` by a
5000-entry certificate table in chunks of 250,
kernel-checked validity and coverage, own
powmod non-Wieferich certificates, plus
criterion and necessary conditions. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a306400.R1.H2 — prime q with p+q²±1 prime, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a306400.R1.H2
- Files: `math/oeis-a306400.R1.H2/OeisA306400Subcases.lean`,
  `math/oeis-a306400.R1.H2/README.md`,
  `math/oeis-a306400.R1.H2/PR-body.md`

Entry 290 is **explicitly non-progress**:
conclusion for `1000 < p ≤ 1492` by a
492-entry witness table in chunks of 123,
kernel-checked validity and coverage, own
trial-division primality, plus criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a100351.R1.H1.R2.H2 — bases with prime shifts, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a100351.R1.H1.R2.H2
- Files: `math/oeis-a100351.R1.H1.R2.H2/OeisA100351Subcases.lean`,
  `math/oeis-a100351.R1.H1.R2.H2/README.md`,
  `math/oeis-a100351.R1.H1.R2.H2/PR-body.md`

Entry 291 is **explicitly non-progress**:
members of the stated set up to `5000` lie in
`{0, 1, 2, 4, 7, 15, 21, 45, 75, 105}` by a
5001-entry certificate table in chunks of at
most 250, kernel-checked validity and coverage,
plus criterion and necessary conditions.
Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a273278.R1.H2 — four squares, square side condition, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a273278.R1.H2
- Files: `math/oeis-a273278.R1.H2/OeisA273278Subcases.lean`,
  `math/oeis-a273278.R1.H2/README.md`,
  `math/oeis-a273278.R1.H2/PR-body.md`

Entry 292 is **explicitly non-progress**:
conclusion for `m ≤ 9999`, `m % 8 = 7` by a
1250-entry witness table in five chunks of
250, kernel-checked validity and coverage,
plus scaling criterion and necessary bounds.
Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a291635.R1.H2 — four squares, prime quadruple linear form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a291635.R1.H2
- Files: `math/oeis-a291635.R1.H2/OeisA291635Subcases.lean`,
  `math/oeis-a291635.R1.H2/README.md`,
  `math/oeis-a291635.R1.H2/PR-body.md`

Entry 293 is **explicitly non-progress**:
conclusion for `4095 < n ≤ 9095`, `¬ 4 ∣ n`,
unconditionally (list hypothesis not needed
in range) by a 5000-entry witness table in
twenty chunks of 250, kernel-checked validity
and coverage, plus list criterion and
necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a340001.R2.H1 — Goldbach pairs, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a340001.R2.H1
- Files: `math/oeis-a340001.R2.H1/OeisA340001Subcases.lean`,
  `math/oeis-a340001.R2.H1/README.md`,
  `math/oeis-a340001.R2.H1/PR-body.md`

Entry 294 is **explicitly non-progress**:
conclusion for even `8 ≤ r ≤ 10008` by a
5001-entry witness table in twenty-one
chunks of at most 250, kernel-checked
validity and coverage, plus criterion and
necessary conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-144208.R1.H4 — power-sum equality, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-144208.R1.H4
- Files: `math/mo-144208.R1.H4/Mo144208Subcases.lean`,
  `math/mo-144208.R1.H4/README.md`,
  `math/mo-144208.R1.H4/PR-body.md`

Entry 295 is **explicitly non-progress**:
conclusion for `5 ≤ n ≤ 30`, `1 ≤ a ≤ 5`,
`2 ≤ b ≤ 5` by a 2600-entry
modulus-certificate table in eleven chunks
of at most 250, kernel-checked validity and
coverage, plus identity family and necessary
bound. Full H4 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a168545.R1.H1 — prime-power values, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a168545.R1.H1
- Files: `math/oeis-a168545.R1.H1/A168545Subcases.lean`,
  `math/oeis-a168545.R1.H1/README.md`,
  `math/oeis-a168545.R1.H1/PR-body.md`

Entry 296 is **explicitly non-progress**:
conclusion for `M ≤ 5000` by a 5001-entry
Lucas-certificate table in twenty-one chunks
of at most 250, kernel-checked validity and
coverage, plus criteria and necessary bounds.
Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a262982.R2.H2 — fourth-power/totient representation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a262982.R2.H2
- Files: `math/oeis-a262982.R2.H2/A262982Subcases.lean`,
  `math/oeis-a262982.R2.H2/README.md`,
  `math/oeis-a262982.R2.H2/PR-body.md`

Entry 297 is **explicitly non-progress**:
conclusion for `1000000 < n ≤ 1005000` by a
5000-entry factorisation-certificate table in
twenty chunks of 250, kernel-checked validity
and coverage, plus criterion and necessary
bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a245852.R1.H1 — zero digit in 8^k, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a245852.R1.H1
- Files: `math/oeis-a245852.R1.H1/A245852Subcases.lean`,
  `math/oeis-a245852.R1.H1/README.md`,
  `math/oeis-a245852.R1.H1/PR-body.md`

Entry 298 is **explicitly non-progress**:
conclusion for `27 < k ≤ 1000` with `k % 500`
in the stated residue list, by a 162-entry
table in two chunks of 81, kernel-checked
digit membership and coverage, plus
digit-position criterion and necessary
conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a065382.R1.H2.R1.H2 — prime between triangular numbers, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a065382.R1.H2.R1.H2
- Files: `math/oeis-a065382.R1.H2.R1.H2/A065382SubSubcases.lean`,
  `math/oeis-a065382.R1.H2.R1.H2/README.md`,
  `math/oeis-a065382.R1.H2.R1.H2/PR-body.md`

Entry 299 is **explicitly non-progress**:
prime between `T_n` and `T_{n+1}` for
`400 < n ≤ 2400`, by a 2000-entry
Lucas-certificate table in eight chunks of
250, kernel-checked validity and coverage,
plus criteria and necessary conditions.
Full stated step untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a079853.R1.H2 — factorial congruence forces p ≡ 3 mod 8, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a079853.R1.H2
- Files: `math/oeis-a079853.R1.H2/A079853Subcases.lean`,
  `math/oeis-a079853.R1.H2/README.md`,
  `math/oeis-a079853.R1.H2/PR-body.md`

Entry 300 is **explicitly non-progress**:
conclusion for primes `p ≤ 2000`, by a
2001-entry certificate table in nine chunks
of at most 250, kernel-checked validity and
coverage (own factorial-modulo checker,
soundness proved), plus examples
`p = 3, 11, 107` and necessary conditions.
Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a087952.R1.H2 — prime p ≡ 1 mod n between n² and 2n², subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a087952.R1.H2
- Files: `math/oeis-a087952.R1.H2/A087952Subcases.lean`,
  `math/oeis-a087952.R1.H2/README.md`,
  `math/oeis-a087952.R1.H2/PR-body.md`

Entry 301 is **explicitly non-progress**:
conclusion for `250 < n ≤ 750`, by a
500-entry Lucas-certificate table in two
chunks of 250, kernel-checked validity and
coverage, plus criteria and necessary
conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a067843.R1.H1 — totient(2q−3)+3 ≠ q for prime q ≡ 3 mod 4, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a067843.R1.H1
- Files: `math/oeis-a067843.R1.H1/A067843Subcases.lean`,
  `math/oeis-a067843.R1.H1/README.md`,
  `math/oeis-a067843.R1.H1/PR-body.md`

Entry 302 is **explicitly non-progress**:
conclusion for primes `q ≤ 5000`,
`q % 4 = 3`, by a 5001-entry certificate
table in twenty-one chunks of at most 250,
kernel-checked validity and coverage
(factorisation of `2 * q - 3`, own
trial-division primality), plus criterion
and necessary conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-461569.R1.H2 — n² ≠ 100(10^a+10^b)+16, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-461569.R1.H2
- Files: `math/mo-461569.R1.H2/Mo461569Subcases.lean`,
  `math/mo-461569.R1.H2/README.md`,
  `math/mo-461569.R1.H2/PR-body.md`

Entry 303 is **explicitly non-progress**:
conclusion for `375501 < n ≤ 380501`, all
`b ≤ a`, by a 5000-entry table in twenty
chunks of 250, kernel-checked validity and
coverage (`a ≤ 9` by size), plus criterion
and necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a359505.R1.H2 — squarefree witness w ≡ 1 mod p, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a359505.R1.H2
- Files: `math/oeis-a359505.R1.H2/A359505Subcases.lean`,
  `math/oeis-a359505.R1.H2/README.md`,
  `math/oeis-a359505.R1.H2/PR-body.md`

Entry 304 is **explicitly non-progress**:
conclusion for prime `65536 < p ≤ 70536`
with `¬ Squarefree (p + 1)`, by a
5000-entry certificate table in twenty
chunks of 250, kernel-checked validity and
coverage (witness `k ≤ 72`, factorisation
into distinct primes `≤ 997`), plus
criterion and necessary conditions. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA234642.conjecture.R2.H1 — Goldbach pair p+q=2t, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA234642.conjecture.R2.H1
- Files: `math/OeisA234642.conjecture.R2.H1/A234642Subcases.lean`,
  `math/OeisA234642.conjecture.R2.H1/README.md`,
  `math/OeisA234642.conjecture.R2.H1/PR-body.md`

Entry 305 is **explicitly non-progress**:
conclusion for composite `8 ≤ t ≤ 5000`,
by a 5001-entry witness table in
twenty-one chunks of at most 250,
kernel-checked validity and coverage
(`p ≤ 173`), plus criterion and necessary
conditions. Full H1 untouched. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a004642.R1.H1.R1.H3.R1.H3 — zero base-3 digit of 2^n, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a004642.R1.H1.R1.H3.R1.H3
- Files: `math/oeis-a004642.R1.H1.R1.H3.R1.H3/A004642Subcases.lean`,
  `math/oeis-a004642.R1.H1.R1.H3.R1.H3/README.md`,
  `math/oeis-a004642.R1.H1.R1.H3.R1.H3/PR-body.md`

Entry 306 is **explicitly non-progress**:
conclusion for `15 < n ≤ 39366` with
`n % 39366` in the stated residue list,
by a 32-entry table (full first period),
kernel-checked digit membership, plus
criterion and necessary conditions.
Full H3 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a005563.R1.H2 — Brocard n² ≠ k!+1, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a005563.R1.H2
- Files: `math/oeis-a005563.R1.H2/A005563Subcases.lean`,
  `math/oeis-a005563.R1.H2/README.md`,
  `math/oeis-a005563.R1.H2/PR-body.md`

Entry 307 is **explicitly non-progress**:
conclusion for `8 ≤ k ≤ 500` by a
493-entry modulus-certificate table,
kernel-checked validity and coverage,
plus criterion, necessary conditions and
sharpness examples. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA233544.conjecture_3.R1.H2.R1.H2 — sigma/totient prime value, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA233544.conjecture_3.R1.H2.R1.H2
- Files: `math/OeisA233544.conjecture_3.R1.H2.R1.H2/A233544Subcases.lean`,
  `math/OeisA233544.conjecture_3.R1.H2.R1.H2/README.md`,
  `math/OeisA233544.conjecture_3.R1.H2.R1.H2/PR-body.md`

Entry 308 is **explicitly non-progress**:
conclusion for odd `401 < n ≤ 5401` by a
2500-entry certificate table,
kernel-checked validity and coverage,
plus criterion and necessary bounds.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a228430.R1.H2 — prime values x^4/x^3 + triangular, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a228430.R1.H2
- Files: `math/oeis-a228430.R1.H2/A228430Subcases.lean`,
  `math/oeis-a228430.R1.H2/README.md`,
  `math/oeis-a228430.R1.H2/PR-body.md`

Entry 309 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer): both conjuncts for
`300 < n ≤ 2300` by a 2000-entry
certificate table, kernel-checked
validity and coverage, plus criterion
and necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews
not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a159802.R1.H2 — prime in [4m²+1, (2m+1)²−2m), subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a159802.R1.H2
- Files: `math/oeis-a159802.R1.H2/A159802Subcases.lean`,
  `math/oeis-a159802.R1.H2/README.md`,
  `math/oeis-a159802.R1.H2/PR-body.md`

Entry 310 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
structural candidates analysed, no
elementary full proof found): conclusion
for `500 < m ≤ 1500` by a 1000-entry
Lucas certificate table, kernel-checked
validity and coverage, plus criteria and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews
not read or used; nothing submitted
upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### mo-273976.R1.H1 — Mersenne factorisation exponent ≤ 2, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-273976.R1.H1
- Files: `math/mo-273976.R1.H1/Mo273976Subcases.lean`,
  `math/mo-273976.R1.H1/README.md`,
  `math/mo-273976.R1.H1/PR-body.md`

Entry 311 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
counterexample search to `q ≤ 5,000,000`
empty, structural order fact proved, no
elementary full proof found): conclusion
for prime `q ≤ 5000`, all primes `p`, by
a 5001-entry certificate table,
kernel-checked validity and coverage,
plus criterion and necessary conditions.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a053001.R2.H1 — Legendre prime between squares, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a053001.R2.H1
- Files: `math/oeis-a053001.R2.H1/A053001Subcases.lean`,
  `math/oeis-a053001.R2.H1/README.md`,
  `math/oeis-a053001.R2.H1/PR-body.md`

Entry 312 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
Sierpinski covering sets incomplete,
Wolstenholme search empty, binomial-AP
families analysed, no elementary full
proof found): conclusion for
`1 ≤ N ≤ 2000` by a 2000-entry
Lucas-certificate table, kernel-checked
validity and coverage, plus criteria and
necessary conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a360821.R1.H2.R1.H1 — prime b²+1 above a, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a360821.R1.H2.R1.H1
- Files: `math/oeis-a360821.R1.H2.R1.H1/A360821Subcases.lean`,
  `math/oeis-a360821.R1.H2.R1.H1/README.md`,
  `math/oeis-a360821.R1.H2.R1.H1/PR-body.md`

Entry 313 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
mo-375295 scaling search empty,
oeis-a110073 structural analysis
incomplete, no elementary full proof
found): conclusion for `a ≤ 2000` by a
2001-entry Lucas-certificate table,
kernel-checked validity and coverage,
plus criterion and necessary condition.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a191363.R1.H1 — sigma equation, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a191363.R1.H1
- Files: `math/oeis-a191363.R1.H1/A191363Subcases.lean`,
  `math/oeis-a191363.R1.H1/README.md`,
  `math/oeis-a191363.R1.H1/PR-body.md`

Entry 314 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
Mersenne trinomial and triangular
divisor-count candidates analysed, sigma
search to 500000 empty apart from excluded
u=3, no elementary full proof found):
conclusion for `u ≤ 5000` by a 2500-entry
factorisation-certificate table,
kernel-checked validity and coverage,
plus semiprime criterion, necessary
conditions and sharpness. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a220419.R1.H2 — prime splitting, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a220419.R1.H2
- Files: `math/oeis-a220419.R1.H2/A220419Subcases.lean`,
  `math/oeis-a220419.R1.H2/README.md`,
  `math/oeis-a220419.R1.H2/PR-body.md`

Entry 315 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
Sierpinski existential candidate analysed
and released, no elementary full proof
found): conclusion for `557 < n ≤ 2557`
by a 2000-entry Pratt/Lucas-certificate
table, kernel-checked validity and
coverage, plus criterion and necessary
conditions. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a228431.R1.H2 — prime splitting, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a228431.R1.H2
- Files: `math/oeis-a228431.R1.H2/A228431Subcases.lean`,
  `math/oeis-a228431.R1.H2/README.md`,
  `math/oeis-a228431.R1.H2/PR-body.md`

Entry 316 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
oeis-a212211/oeis-a248369/oeis-a246907
analysed and released with notes, no
elementary full proof found): conclusion
for `764 < n ≤ 2764` by a 2000-entry
Pratt/Lucas-certificate table, kernel-checked
validity and coverage, plus criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a234504.R1.H2 — totient splitting, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a234504.R1.H2
- Files: `math/oeis-a234504.R1.H2/A234504Subcases.lean`,
  `math/oeis-a234504.R1.H2/README.md`,
  `math/oeis-a234504.R1.H2/PR-body.md`

Entry 317 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
OeisA109905/oeis-a068869/oeis-a338472
analysed and released with notes, no
elementary full proof found): conclusion
for `140 < n ≤ 340` by a 200-entry
certificate table, kernel-checked validity
and coverage, plus criterion and necessary
condition. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a083339.R1.H1 — Goldbach m = 0 mod 4, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a083339.R1.H1
- Files: `math/oeis-a083339.R1.H1/A083339Subcases.lean`,
  `math/oeis-a083339.R1.H1/README.md`,
  `math/oeis-a083339.R1.H1/PR-body.md`

Entry 318 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
oeis-a387947/oeis-a007366/Erdos324
analysed and searched, no elementary full
proof found): conclusion for
`6 ≤ m ≤ 4004`, `m % 4 = 0` by a
1000-entry certificate table, kernel-checked
validity and coverage, plus criterion and
necessary conditions. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a182481.R1.H2 — twin-prime-type 6kn±1, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a182481.R1.H2
- Files: `math/oeis-a182481.R1.H2/A182481Subcases.lean`,
  `math/oeis-a182481.R1.H2/README.md`,
  `math/oeis-a182481.R1.H2/PR-body.md`

Entry 319 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
mo-388795/OeisA1157/Erdos463/OeisA210186/
mo-393993 analysed and searched, no
elementary full proof found): conclusion for
`1000 < n ≤ 3000` by a 2000-entry
certificate table, kernel-checked validity
and coverage, plus criterion and necessary
conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a072868.R1.H2 — aliquot sigma iteration, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a072868.R1.H2
- Files: `math/oeis-a072868.R1.H2/A072868Subcases.lean`,
  `math/oeis-a072868.R1.H2/README.md`,
  `math/oeis-a072868.R1.H2/PR-body.md`

Entry 320 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
oeis-a092356/arxiv-2511.19744/Erdos470/
oeis-a351832/oeis-a064807 analysed and
searched, no elementary full proof found):
conclusion for even `k ≤ 4000` not a power of
two by a 2000-entry certificate table,
kernel-checked validity and coverage, plus
abundant criterion and necessary conditions.
Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a308028.R1.H2 — odd prime triple, square form, subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a308028.R1.H2
- Files: `math/oeis-a308028.R1.H2/A308028Subcases.lean`,
  `math/oeis-a308028.R1.H2/README.md`,
  `math/oeis-a308028.R1.H2/PR-body.md`

Entry 321 is **explicitly non-progress**
(fallback after a bounded genuine-solve
attempt under the user's 2026-12-23
"Try harder to genuinely solve the
problem" steer; eight scout batches,
oeis-a246133/mse-3202090 analysed and
searched, no elementary full proof found):
conclusion for `1006 < n ≤ 3006` by a
2000-entry certificate table, kernel-checked
validity and coverage, plus criterion and
necessary parity conditions. Full H2
untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Erdos430.erdos_430.R1.H1.R1.H1.R1.H2 — square-root inequalities, FULL proof (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos430.erdos_430.R1.H1.R1.H1.R1.H2
- Files: `math/Erdos430.erdos_430.R1.H1.R1.H1.R1.H2/Erdos430H2.lean`,
  `math/Erdos430.erdos_430.R1.H1.R1.H1.R1.H2/README.md`,
  `math/Erdos430.erdos_430.R1.H1.R1.H1.R1.H2/PR-body.md`

Entry 322 is a **FULL proof** of the stated
H2 (genuine-solve steer, eight scout
batches; oeis-a057368/Erdos287 analysed and
searched, no elementary proof there):
eventually in `c`, for `D ≤ 2c`,
`√D + 2 + √c / 32 ≤ 2√c` and
`√D < d ≤ √D + 2 + 2(√c / 32)` gives
`5d ≤ c`, `2d² < 2D + c`, proved
elementarily for `c ≥ 10000` via
`2√D ≤ 3√c` and `8d ≤ 8√D + √c`.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream
(no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a343387.R1.H2.R1.H1.R1.H2 — ternary form representation subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a343387.R1.H2.R1.H1.R1.H2
- Files: `math/oeis-a343387.R1.H2.R1.H1.R1.H2/A343387H2.lean`,
  `math/oeis-a343387.R1.H2.R1.H1.R1.H2/README.md`,
  `math/oeis-a343387.R1.H2.R1.H1.R1.H2/PR-body.md`

Entry 323 is explicitly **non-progress**
(genuine-solve steer, eight scout batches;
Erdos307, almost-perfect oeis-a215926 and
consecutive 3-full Erdos366 analysed and
searched, no elementary full proof):
conclusion of the stated H2 for
`500150 < m ≤ 502150` by a 2000-entry
witness table in eight chunks of 250,
kernel-checked validity and coverage, plus
even-witness criterion and necessary
bounds. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a160325.R1.H2.R1.H2 — ternary form representation subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a160325.R1.H2.R1.H2
- Files: `math/oeis-a160325.R1.H2.R1.H2/A160325H2.lean`,
  `math/oeis-a160325.R1.H2.R1.H2/README.md`,
  `math/oeis-a160325.R1.H2.R1.H2/PR-body.md`

Entry 324 is explicitly **non-progress**
(genuine-solve steer, eight scout batches;
exponential Diophantine, factorial-sum,
Mersenne-squarefree and
`3^(2^k)+2^(2^k)` candidates analysed and
searched, no elementary full proof):
conclusion of the stated H2 for
`350 < n ≤ 2350` by a 2000-entry witness
table in eight chunks of 250,
kernel-checked validity and coverage, plus
exact criterion and necessary bounds. Full
H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### OeisA262824.conjecture_3.R1.H2 — quaternary form representation subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA262824.conjecture_3.R1.H2
- Files: `math/OeisA262824.conjecture_3.R1.H2/A262824C3H2.lean`,
  `math/OeisA262824.conjecture_3.R1.H2/README.md`,
  `math/OeisA262824.conjecture_3.R1.H2/PR-body.md`

Entry 325 is explicitly **non-progress**
(genuine-solve steer, eight scout batches;
binomial prime divisor, algebraic step,
factorial valuations, sigma equations and
prime-pair divisibility candidates analysed
and searched, no elementary full proof):
conclusion of the stated H2 for
`4999 < n ≤ 6999` by a 2000-entry witness
table in eight chunks of 250,
kernel-checked validity and coverage, plus
square criterion and necessary bounds. Full
H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Erdos307.erdos_307.R2.H1.R1.H1 — algebraic step, FULL proof (math, Lean)

- Problem page: https://lefttosolve.com/p/Erdos307.erdos_307.R2.H1.R1.H1
- Files: `math/Erdos307.erdos_307.R2.H1.R1.H1/Erdos307H1.lean`,
  `math/Erdos307.erdos_307.R2.H1.R1.H1/README.md`,
  `math/Erdos307.erdos_307.R2.H1.R1.H1/PR-body.md`

Entry 326 is a **full proof** of the stated
H1 (genuine-solve steer, seven scout batches
a–g, stopped on finding this tractable
target; sigma-equation and polynomial
candidates analysed, no claim): coprime
`a b`, `0 < b ≤ a`, `1 < l`,
`a² + b² < l(ab)`, `bc + ad = a² + b²` and
`(l ∣ a ∧ l ∣ d) ∨ (l ∣ b ∧ l ∣ c)` imply
`c = b`, by coprimality forcing `c = b + at`,
`d + bt = a`, size giving `t < l`, and
divisibility giving `l ∣ t`. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a228424.R1.H1 — triangular-plus-square representations, FULL proof (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a228424.R1.H1
- Files: `math/oeis-a228424.R1.H1/A228424H1.lean`,
  `math/oeis-a228424.R1.H1/README.md`,
  `math/oeis-a228424.R1.H1/PR-body.md`

Entry 327 is a **full proof** of the stated
H1 (genuine-solve steer, four scout batches
a–d, stopped on finding this tractable
target; construction, perfect-power and
prime-pair candidates analysed, no claim):
if `8p + 1 = 9^k * ((12u+1)^2 + 8(3v)^2)`
then at least `k+1` distinct `x` satisfy
`p = x(x+1)/2 + y^2`, via
`π^j π̄^(2k-j) α` in `ℤ[√-2]` for
`j = 0, …, k`, distinct by exact `π`-adic
valuation. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream (no fork).

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a230121.R1.H2 — triangular-number splitting, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230121.R1.H2
- Files: `math/oeis-a230121.R1.H2/A230121H2.lean`,
  `math/oeis-a230121.R1.H2/README.md`,
  `math/oeis-a230121.R1.H2/PR-body.md`

Entry 328 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a–h; digit-valuation, divisor-interval
and prime-divisor candidates analysed,
no full proof; no linear family for
`n ≡ 2 [MOD 5]`, denominators ≤ 100
searched): the stated H2 conclusion for
`n = 5*m + 2`, `3 ≤ m ≤ 402` (`n ≤ 2012`),
by a 400-entry kernel-checked witness
table, plus criterion and necessary
bounds. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### Oppermann.oppermann_conjecture.R1.H2.R1.H2 — Oppermann prime intervals, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/Oppermann.oppermann_conjecture.R1.H2.R1.H2
- Files: `math/Oppermann.oppermann_conjecture.R1.H2.R1.H2/OppermannSubcases.lean`,
  `math/Oppermann.oppermann_conjecture.R1.H2.R1.H2/README.md`,
  `math/Oppermann.oppermann_conjecture.R1.H2.R1.H2/PR-body.md`

Entry 329 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a–h; central-binomial residue,
Euler-pseudoprime, covering-set, repunit
and digit-product candidates
analysed/searched, no full proof): the
stated H2 conclusion for
`1000 ≤ m ≤ 1999`, by a 1000-entry
kernel-checked Lucas-certificate table,
plus criteria and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a047949.R1.H2 — symmetric prime pair, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a047949.R1.H2
- Files: `math/oeis-a047949.R1.H2/A047949H2Subcases.lean`,
  `math/oeis-a047949.R1.H2/README.md`,
  `math/oeis-a047949.R1.H2/PR-body.md`

Entry 330 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a–h; polynomial-cubes, Wilson-type,
base-3 digit and cusp-form candidates
analysed/searched, no full proof): the
stated H2 conclusion for
`1001 < n ≤ 3001`, by a 2000-entry
kernel-checked witness table, plus
criterion and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a022552.R1.H2 — two squares and a cube, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a022552.R1.H2
- Files: `math/oeis-a022552.R1.H2/A022552Subcases.lean`,
  `math/oeis-a022552.R1.H2/README.md`,
  `math/oeis-a022552.R1.H2/PR-body.md`

Entry 331 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a–h; Giuga-sum, zero-digit, prime-step,
union-closed, mex-array and Sidon
candidates analysed/searched, no full
proof): the stated H2 conclusion for
`500 < n ≤ 2500`, by a 2000-entry
kernel-checked witness table, plus
criterion and necessary bounds.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a046927.R1.H1.R1.H2 — odd n as p + 2q, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a046927.R1.H1.R1.H2
- Files: `math/oeis-a046927.R1.H1.R1.H2/A046927Subcases.lean`,
  `math/oeis-a046927.R1.H1.R1.H2/README.md`,
  `math/oeis-a046927.R1.H1.R1.H2/PR-body.md`

Entry 332 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; fractional-part, sigma-sigma,
abundancy and bounded-squares candidates
analysed/searched, no full proof): the
stated H2 conclusion for odd
`5000 < n ≤ 8999`, by a 2000-entry
kernel-checked witness table, plus
criterion and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a104246.R1.H2 — five tetrahedral numbers, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a104246.R1.H2
- Files: `math/oeis-a104246.R1.H2/A104246Subcases.lean`,
  `math/oeis-a104246.R1.H2/README.md`,
  `math/oeis-a104246.R1.H2/PR-body.md`

Entry 333 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; Proth-type primality, magic-square,
Pell-type and Mersenne/Wagstaff candidates
analysed/searched, no full proof): the
stated H2 conclusion for `300 < n ≤ 2300`,
by a 2000-entry kernel-checked witness
table, plus criterion and necessary
conditions. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or
used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a391563.R2.H1 — prime plus reversed prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a391563.R2.H1
- Files: `math/oeis-a391563.R2.H1/A391563Subcases.lean`,
  `math/oeis-a391563.R2.H1/README.md`,
  `math/oeis-a391563.R2.H1/PR-body.md`

Entry 334 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; Fermat-factor, abundancy-doubling,
Zeckendorf and cubes candidates
analysed/searched, no full proof): the
stated H1 conclusion for even
`12 ≤ n ≤ 4010`, by a 2000-entry
kernel-checked witness table, plus
criterion and necessary conditions.
Full H1 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a219966.R1.H2 — prime splitting with q+6 prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a219966.R1.H2
- Files: `math/oeis-a219966.R1.H2/A219966Subcases.lean`,
  `math/oeis-a219966.R1.H2/README.md`,
  `math/oeis-a219966.R1.H2/PR-body.md`

Entry 335 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; power-difference, base-3 digit,
Artin-Schreier and construction
candidates analysed/searched, no full
proof): the stated H2 conclusion for
`1011 < n ≤ 3011`, by a 2000-entry
kernel-checked witness table, plus
criterion and necessary conditions.
Full H2 untouched. Crowding unverified;
handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a004642.R1.H1.R1.H2 — zero base-3 digit of 2^n, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a004642.R1.H1.R1.H2
- Files: `math/oeis-a004642.R1.H1.R1.H2/A004642Subcases.lean`,
  `math/oeis-a004642.R1.H1.R1.H2/README.md`,
  `math/oeis-a004642.R1.H1.R1.H2/PR-body.md`

Entry 336 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; sigma-primality, factorial-cube,
primitive-root and Sidon candidates
analysed/searched, no full proof): the
stated H2 conclusion for `n ≤ 181520`
with the listed residues mod 1458, by a
2000-entry kernel-checked digit-position
certificate table, plus criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a227908.R1.H2 — prime pair p+q=2n with (p-1)^2+q^2 prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a227908.R1.H2
- Files: `math/oeis-a227908.R1.H2/A227908Subcases.lean`,
  `math/oeis-a227908.R1.H2/README.md`,
  `math/oeis-a227908.R1.H2/PR-body.md`

Entry 337 is explicitly **non-progress**
(genuine-solve steer, eight scout batches
a-h; palindrome-AP, Fibonacci-lcm,
nonsquare-`2^p+1` and repunit candidates
analysed/searched, no full proof): the
stated H2 conclusion for `643 < n ≤ 2643`,
by a 2000-entry kernel-checked Pratt/Lucas
certificate table, plus criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib
v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print
axioms` standard only.

### oeis-a230351.R1.H2 — prime splitting p+q=n with 2p^2-1, 2q^2-1 prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a230351.R1.H2
- Files: `math/oeis-a230351.R1.H2/A230351Subcases.lean`,
  `math/oeis-a230351.R1.H2/README.md`,
  `math/oeis-a230351.R1.H2/PR-body.md`

Entry 338 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
Euclid squarefree, `2^k mod k`, binomial-cover,
totient-duplicate, divisor-difference, Erdos 11
and almost-perfect candidates analysed/searched,
no full proof): the stated H2 conclusion for
`750 < n ≤ 2750`, by a 2000-entry kernel-checked
Pratt/Lucas certificate table, plus criterion
and necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a273568.R1.H2.R1.H2 — four squares with cube linear form, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a273568.R1.H2.R1.H2
- Files: `math/oeis-a273568.R1.H2.R1.H2/A273568Subcases.lean`,
  `math/oeis-a273568.R1.H2.R1.H2/README.md`,
  `math/oeis-a273568.R1.H2.R1.H2/PR-body.md`

Entry 339 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
pseudoprime-divisibility, prime-gap and
Erdos 11 finite-bound candidates
analysed/searched, no full proof): the stated
H2 conclusion for `450 < n ≤ 2450`, by a
2000-entry kernel-checked witness table, plus
criterion and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a214891.R1.H2.R3.H2 — two squares and two fourth powers, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a214891.R1.H2.R3.H2
- Files: `math/oeis-a214891.R1.H2.R3.H2/A214891Subcases.lean`,
  `math/oeis-a214891.R1.H2.R3.H2/README.md`,
  `math/oeis-a214891.R1.H2.R3.H2/PR-body.md`

Entry 340 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
factorial-square, Pell-type, Fermat-type and
sigma-xor candidates analysed/searched, no
full proof): the stated H2 conclusion for
`10000 < m ≤ 18000` with `m % 4 = 0`,
`m % 16 ≠ 0`, by a 2000-entry kernel-checked
witness table, plus criterion and necessary
bounds. Full H2 untouched. Crowding
unverified; handoffs/reviews not read or used;
nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### OeisA237720.conjecture_3.R1.H2.R1.H2 — prime below n with prime sqrt(n+p), non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA237720.conjecture_3.R1.H2.R1.H2
- Files: `math/OeisA237720.conjecture_3.R1.H2.R1.H2/A237720Subcases.lean`,
  `math/OeisA237720.conjecture_3.R1.H2.R1.H2/README.md`,
  `math/OeisA237720.conjecture_3.R1.H2.R1.H2/PR-body.md`

Entry 341 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
`n^6+6^n`, Giuga-type, primitive-root prime,
Brocard rough step and almost-perfect
candidates analysed/searched, no full proof):
the stated H2 conclusion for
`10002 < n ≤ 12002`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a245203.R1.H2.R1.H2 — prime pair 4(n±k)+3, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a245203.R1.H2.R1.H2
- Files: `math/oeis-a245203.R1.H2.R1.H2/A245203Subcases.lean`,
  `math/oeis-a245203.R1.H2.R1.H2/README.md`,
  `math/oeis-a245203.R1.H2.R1.H2/PR-body.md`

Entry 342 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
digit-product, Mersenne-exponent,
Giuga/Carmichael-type and Beal-step candidates
analysed/searched, no full proof):
the stated H2 conclusion for
`1150 < n ≤ 3150`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### wpc-four-prime-squares.R1.H1 — four prime squares, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/wpc-four-prime-squares.R1.H1
- Files: `math/wpc-four-prime-squares.R1.H1/FourPrimeSquaresSubcases.lean`,
  `math/wpc-four-prime-squares.R1.H1/README.md`,
  `math/wpc-four-prime-squares.R1.H1/PR-body.md`

Entry 343 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
Wolstenholme-converse, factorial-residue,
sigma-existential and exact-prime-gap
candidates analysed/searched, no full proof):
the stated H1 conclusion for
`n = 48 * t + 4`, `1 ≤ t ≤ 2000`, by a
2000-entry kernel-checked witness table, plus
criterion and necessary conditions. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### OeisA262824.conjecture_4.R1.H2 — square/cube/fourth-power representation, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA262824.conjecture_4.R1.H2
- Files: `math/OeisA262824.conjecture_4.R1.H2/A262824C4H2.lean`,
  `math/OeisA262824.conjecture_4.R1.H2/README.md`,
  `math/OeisA262824.conjecture_4.R1.H2/PR-body.md`

Entry 344 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
gcd-dynamical, sigma-equation,
quadratic-prime-power and totient-square
candidates analysed/searched, no full proof):
the stated H2 conclusion for
`4999 < n ≤ 6999`, by a 2000-entry
kernel-checked witness table, plus square
criterion and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a306790.R1.H2 — pentagonal/triangular representation, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a306790.R1.H2
- Files: `math/oeis-a306790.R1.H2/A306790H2.lean`,
  `math/oeis-a306790.R1.H2/README.md`,
  `math/oeis-a306790.R1.H2/PR-body.md`

Entry 345 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
Hardy–Littlewood, Cerny-potential,
divisor-count and zero-digit candidates
analysed/searched, no full proof):
the stated H2 conclusion for
`300 < n ≤ 2300`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a282135.R1.H2.R1.H1 — prime pair summing to 6k, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a282135.R1.H2.R1.H1
- Files: `math/oeis-a282135.R1.H2.R1.H1/A282135H1.lean`,
  `math/oeis-a282135.R1.H2.R1.H1/README.md`,
  `math/oeis-a282135.R1.H2.R1.H1/PR-body.md`

Entry 346 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
radical-bound, Egyptian-fraction, square-
condition, recurrence, product-equation and
prime-step candidates analysed/searched, no
full proof):
the stated H1 conclusion for
`2 ≤ k ≤ 2001`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2 — symmetric prime pair around n, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2
- Files: `math/oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2/A325142H2Subcases.lean`,
  `math/oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2/README.md`,
  `math/oeis-a325142.R1.H2.R1.H2.R1.H4.R1.H2/PR-body.md`

Entry 347 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
smooth-square, psi-implication, prime-list,
recurrence, prime-set, inverse-interval and
sigma-Mersenne candidates analysed/searched, no
full proof):
the stated H2 conclusion for
`9150 < n ≤ 11150`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a099019.R1.H1.R1.H2.R1.H2 — prime sum or difference for k divisible by 4, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a099019.R1.H1.R1.H2.R1.H2
- Files: `math/oeis-a099019.R1.H1.R1.H2.R1.H2/A099019H2Subcases.lean`,
  `math/oeis-a099019.R1.H1.R1.H2.R1.H2/README.md`,
  `math/oeis-a099019.R1.H1.R1.H2.R1.H2/PR-body.md`

Entry 348 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
totient-existential, 4-full sum, binomial
minFac and totient-product candidates
analysed/searched, no full proof):
the stated H2 conclusion via sum for
`303 < k ≤ 8300`, `k % 4 = 0`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a242442.R1.H2.R1.H2 — ternary quadratic form representation, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a242442.R1.H2.R1.H2
- Files: `math/oeis-a242442.R1.H2.R1.H2/A242442H2Subcases.lean`,
  `math/oeis-a242442.R1.H2.R1.H2/README.md`,
  `math/oeis-a242442.R1.H2.R1.H2/PR-body.md`

Entry 349 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
exponential-sum, cubic/Pell, pronic-product,
floor-iteration and sigma-equation candidates
analysed/searched, no full proof):
the stated H2 conclusion for even
`2000 < n ≤ 6000`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a281977.R1.H2 — four squares with square linear form, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a281977.R1.H2
- Files: `math/oeis-a281977.R1.H2/A281977H2.lean`,
  `math/oeis-a281977.R1.H2/README.md`,
  `math/oeis-a281977.R1.H2/PR-body.md`

Entry 350 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
Buchi, sigma-iterate, de Polignac, finite-graph
and finite-field candidates analysed/searched,
no full proof): the stated H2 conclusion for
`300 < n ≤ 2300`, by a 2000-entry
kernel-checked witness table, plus criterion
and necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a258139.R1.H1 — prime square plus prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a258139.R1.H1
- Files: `math/oeis-a258139.R1.H1/A258139H1Subcases.lean`,
  `math/oeis-a258139.R1.H1/README.md`,
  `math/oeis-a258139.R1.H1/PR-body.md`

Entry 351 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
sigma prime-power, Erdos11, four-squares,
sigma/totient and odd-perfect candidates
analysed/searched, no full proof): the stated
H1 conclusion for `0 < n ≤ 2000`, by a
2000-entry kernel-checked witness table, plus
criterion and necessary bounds. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a218797.R1.H2.R1.H2 — prime triple with prime sum of squares, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a218797.R1.H2.R1.H2
- Files: `math/oeis-a218797.R1.H2.R1.H2/A218797Subcases.lean`,
  `math/oeis-a218797.R1.H2.R1.H2/README.md`,
  `math/oeis-a218797.R1.H2.R1.H2/PR-body.md`

Entry 352 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
prime constellation, prime-closure, sigma
equation, Mersenne, Fibonacci-binary and
quaternary-form candidates analysed/searched,
no full proof): the stated H2 conclusion for
`1978 < n ≤ 3978`, by a 2000-entry
kernel-checked Pratt/Lucas certificate table,
plus criterion and necessary conditions. Full
H2 untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a070931.R1.H1.R2.H1 — quintic square exclusion, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a070931.R1.H1.R2.H1
- Files: `math/oeis-a070931.R1.H1.R2.H1/A070931Subcases.lean`,
  `math/oeis-a070931.R1.H1.R2.H1/README.md`,
  `math/oeis-a070931.R1.H1.R2.H1/PR-body.md`

Entry 353 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
prime-counting, factorial, functional-equation,
eighth-power, ternary-form and Gaussian-descent
candidates analysed/searched, no full proof):
necessary conditions (`u % 4 = 0`, `u % 3 ≠ 2`,
`z` odd, coprimality, sum-of-two-squares
identity) and the stated H1 conclusion for even
`6 ≤ u ≤ 2000`, by a 998-entry kernel-checked
square-bracket table. Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a303389.R1.H2 — triangular numbers plus powers of five, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a303389.R1.H2
- Files: `math/oeis-a303389.R1.H2/A303389Subcases.lean`,
  `math/oeis-a303389.R1.H2/README.md`,
  `math/oeis-a303389.R1.H2/PR-body.md`

Entry 354 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
base-5 digit, Mersenne p-th power, totient
duplicate, Giuga-type sum, cube-sum set and
prime-counting candidates analysed/searched,
no full proof): the stated H2 conclusion for
`200 < n <= 2200`, by a 2,000-entry
kernel-checked witness table, plus a criterion
and necessary bounds. Full H2 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a085758.R1.H2 — totient duplicate for 1764 dividing x, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a085758.R1.H2
- Files: `math/oeis-a085758.R1.H2/A085758Subcases.lean`,
  `math/oeis-a085758.R1.H2/README.md`,
  `math/oeis-a085758.R1.H2/PR-body.md`

Entry 355 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
sigma mod n, Erdos 699, `10^(2^k)+1`, Rule 30
and `3 * totient k = k + 1` candidates
analysed/searched, no full proof): the stated
H2 conclusion whenever `¬ 43^2 ∣ x`, via the
totient-preserving `43`/`42` transformation,
and under `27 ∣ x` whenever `¬ 127^2 ∣ x` via
the `127`/`126` transformation, plus necessary
witness conditions. The case `43^2 ∣ x`
without extra hypotheses and the full H2 are
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a047160.R1.H2.R1.H2 — symmetric prime pair around n, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a047160.R1.H2.R1.H2
- Files: `math/oeis-a047160.R1.H2.R1.H2/A047160H2Subcases.lean`,
  `math/oeis-a047160.R1.H2.R1.H2/README.md`,
  `math/oeis-a047160.R1.H2.R1.H2/PR-body.md`

Entry 356 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
`2^n ± n` both prime, finite residue
classification and `2^4002 + 3` prime
certificate candidates analysed/searched, no
full proof): symmetric primes `n - m`, `n + m`
for `3000 < n ≤ 5000` by a 2000-entry
kernel-checked witness table, plus criterion
and necessary conditions. Full target
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a002620.R2.H2.R1.H1 — prime between consecutive squares, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a002620.R2.H2.R1.H1
- Files: `math/oeis-a002620.R2.H2.R1.H1/A002620H1Subcases.lean`,
  `math/oeis-a002620.R2.H2.R1.H1/README.md`,
  `math/oeis-a002620.R2.H2.R1.H1/PR-body.md`

Entry 357 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
prime-gap cube, finite twin-like set, Erdos699
binomial gcd and `n^k-k` candidates
analysed/searched, no full proof): a prime
between `m^2` and `(m+1)^2` for
`2092 ≤ m ≤ 4091`, by a 2,000-entry
Pratt/Lucas certificate table kernel-checked
in eight chunks of 250, plus a criterion and
necessary bounds. Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a100570.R1.H1 — square plus product of two primes, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a100570.R1.H1
- Files: `math/oeis-a100570.R1.H1/A100570H1Subcases.lean`,
  `math/oeis-a100570.R1.H1/README.md`,
  `math/oeis-a100570.R1.H1/PR-body.md`

Entry 358 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
union-closed min-size-3, factorial-modulus,
sigma-of-square, coprime-orders and
triperfect candidates analysed/searched, no
full proof): `n = k^2 + p*q` with `p q` prime
for even `1024 ≤ n ≤ 5022`, by a 2,000-entry
witness table kernel-checked in eight chunks
of 250, plus a criterion and necessary
bounds. Full H1 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a020483.R1.H2.R1.H4 — prime p with p + 2n prime, non-progress subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a020483.R1.H2.R1.H4
- Files: `math/oeis-a020483.R1.H2.R1.H4/A020483H4Subcases.lean`,
  `math/oeis-a020483.R1.H2.R1.H4/README.md`,
  `math/oeis-a020483.R1.H2.R1.H4/PR-body.md`

Entry 359 is explicitly **non-progress**
(genuine-solve steer, eight scout batches a-h;
Giuga-type, evil-binomial, exponential
Diophantine and sigma candidates
analysed/searched, no full proof): prime `p`
with `p + 2 * n` prime for `5500 < n ≤ 7500`,
by a 2,000-entry witness table kernel-checked
in eight chunks of 250, plus a criterion and
necessary conditions. Full H4 untouched.
Crowding unverified; handoffs/reviews not read
or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### mo-514613.R3.H1 — prime-distance matrix determinant nonzero, FULL proof (math, Lean)

- Problem page: https://lefttosolve.com/p/mo-514613.R3.H1
- Files: `math/mo-514613.R3.H1/Mo514613H1.lean`,
  `math/mo-514613.R3.H1/README.md`,
  `math/mo-514613.R3.H1/PR-body.md`

Entry 360 is a **FULL proof** (genuine-solve
steer, eight scout batches a-h; prime-counting
ceilRoot, `5^k` digit-zero, palindrome-base,
odd-perfect and equal-prime-order candidates
analysed/searched first): for `4 ≤ n ≤ 100`,
the determinant over `ZMod 65521` of the matrix
with entries `1` if `|i - j|` is prime, else
`0`, is nonzero. Certificate inverse matrices
for each n, rows encoded as single Nats in base
8388608, kernel-checked digitwise mod 65521
against the identity, with a proved soundness
lemma giving `A * B = 1`. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a377879.R1.H1 — almost-perfect square subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a377879.R1.H1
- Files: `math/oeis-a377879.R1.H1/A377879H1Subcases.lean`,
  `math/oeis-a377879.R1.H1/README.md`,
  `math/oeis-a377879.R1.H1/PR-body.md`

Entry 361 is **explicitly non-progress**
(genuine-solve steer; desk dealing returned
`main_index_unavailable` for eight scout
batches and retries, so stored scout metadata
was used and no lease/desk notes were obtained,
disclosed; Mersenne-type, digit-sum-iteration
and semiprime-Goldbach candidates analysed
first): for odd `m ≥ 3`, `σ(m^2) ≠ 2*m^2-1`
when `m` has at most two distinct prime
factors (proved sigma product bound), and for
odd `9 ≤ m ≤ 2001` by a 997-entry
factorisation-certificate table, kernel-checked
in chunks of at most 250. Equality forces at
least three distinct prime factors. Full H1
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### OeisA234246.conjecture_3.R1.H2 — distinct-prime Goldbach subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA234246.conjecture_3.R1.H2
- Files: `math/OeisA234246.conjecture_3.R1.H2/A234246H2Subcases.lean`,
  `math/OeisA234246.conjecture_3.R1.H2/README.md`,
  `math/OeisA234246.conjecture_3.R1.H2/PR-body.md`

Entry 362 is **explicitly non-progress**
(genuine-solve steer; desk dealing still
returned `main_index_unavailable`, so stored
scout metadata was used and no lease/desk
notes were obtained, disclosed; Fermat-number,
cousin-prime-gap, smooth S-unit,
Sierpinski-type and `n^6 + 6^n` candidates
analysed first): distinct primes `p q` with
`p + q = e` and `p ≤ 128` for even
`8 ≤ e ≤ 4006`, by a 2000-entry witness table,
kernel-checked in eight chunks of 250, plus
the criterion `e - 3` prime and necessary
witness conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a007374.R1.H1.R2.H1 — totient-duplicate subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a007374.R1.H1.R2.H1
- Files: `math/oeis-a007374.R1.H1.R2.H1/A007374Subcases.lean`,
  `math/oeis-a007374.R1.H1.R2.H1/README.md`,
  `math/oeis-a007374.R1.H1.R2.H1/PR-body.md`

Entry 363 is **explicitly non-progress**
(genuine-solve steer; desk dealing still
returned `main_index_unavailable`, so stored
scout metadata was used and no lease/desk
notes were obtained, disclosed;
prime-constellation, sigma/totient equation,
scaled sixth-power, factorial-square and
fifth-power candidates analysed first): a
totient duplicate whenever at least one of
`5, 13, 29, 173, 3613` does not divide `x`,
by `y = q*x/(q-1)`, plus a conditional
`37`/`36` criterion under `27 ∣ x` and the
necessary condition that otherwise all five
primes squared divide `x`. Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a219026.R1.H1.R1.H2.R1.H2 — prime triple subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a219026.R1.H1.R1.H2.R1.H2
- Files: `math/oeis-a219026.R1.H1.R1.H2.R1.H2/A219026H2Subcases.lean`,
  `math/oeis-a219026.R1.H1.R1.H2.R1.H2/README.md`,
  `math/oeis-a219026.R1.H1.R1.H2.R1.H2/PR-body.md`

Entry 364 is **explicitly non-progress**
(genuine-solve steer; eight scout batches,
desk recovered after the iterations 173-175
outage; UnionClosed tight, ternary-form,
`2^n(√3 ± √2)` and totient-product candidates
analysed first): for odd `1150 < n ≤ 3149` a
prime `p ≤ n` with `2n - p` and `2n + p - 2`
both prime, by a 1000-entry witness table,
kernel-checked, plus a `p = 3` criterion and
necessary conditions. Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a072296.R1.H2 — distinct symmetric prime pair subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a072296.R1.H2
- Files: `math/oeis-a072296.R1.H2/A072296H2Subcases.lean`,
  `math/oeis-a072296.R1.H2/README.md`,
  `math/oeis-a072296.R1.H2/PR-body.md`

Entry 365 is **explicitly non-progress**
(genuine-solve steer; eight scout batches;
mse-3897185, oeis-a056851, oeis-a267824,
oeis-a060318 and oeis-a085758.R2 candidates
analysed first): for every `5 ≤ q ≤ 2004`
distinct primes `r, s` with `r + s = 2q`, by a
2000-entry witness table, kernel-checked,
plus an `r = 3` criterion and necessary
conditions (both witnesses odd). Full H2
untouched. Crowding unverified;
handoffs/reviews not read or used; nothing
submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### OeisA227923.conjecture_4.R1.H2.R1.H2 — prime quadruple split subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA227923.conjecture_4.R1.H2.R1.H2
- Files: `math/OeisA227923.conjecture_4.R1.H2.R1.H2/A227923H2Subcases.lean`,
  `math/OeisA227923.conjecture_4.R1.H2.R1.H2/README.md`,
  `math/OeisA227923.conjecture_4.R1.H2.R1.H2/PR-body.md`

Entry 366 is **explicitly non-progress**
(genuine-solve steer; eight scout batches;
mo-243771, mse-5097283, oeis-a227282 and
oeis-a230261 candidates analysed first):
for every `1151 < n ≤ 2151` a split
`x + y = n` with `6x-1`, `12x-1`, `6y-1`,
`6y+5` all prime, by a 1000-entry witness
table, kernel-checked, plus an `x = 1`
criterion and necessary conditions
(`x < n`, `y < n`). Full H2 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### OeisA303656.conjecture.R1.H2.R1.H3 — prime-factor parity subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/OeisA303656.conjecture.R1.H2.R1.H3
- Files: `math/OeisA303656.conjecture.R1.H2.R1.H3/A303656H3Subcases.lean`,
  `math/OeisA303656.conjecture.R1.H2.R1.H3/README.md`,
  `math/OeisA303656.conjecture.R1.H2.R1.H3/PR-body.md`

Entry 367 is **explicitly non-progress**
(genuine-solve steer; eight scout batches;
Erdos366, arxiv-2602.08286, mo-503833 and
oeis-a032446 candidates analysed first):
for every `500 < n ≤ 4500`, `n % 4 = 3`,
witnesses `c, d` with `9^c + 5^d ≤ n` and
every prime factor `q ≡ 3 [MOD 4]` of the
remainder to an even power, by a
1000-entry factorisation-certificate table,
kernel-checked, plus a remainder-1
criterion and necessary conditions.
Full H3 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

### oeis-a349661.R1.H2.R1.H2.R1.H1 — fourth-power representation subcases (math, Lean)

- Problem page: https://lefttosolve.com/p/oeis-a349661.R1.H2.R1.H2.R1.H1
- Files: `math/oeis-a349661.R1.H2.R1.H2.R1.H1/A349661H1Subcases.lean`,
  `math/oeis-a349661.R1.H2.R1.H2.R1.H1/README.md`,
  `math/oeis-a349661.R1.H2.R1.H2.R1.H1/PR-body.md`

Entry 368 is **explicitly non-progress**
(genuine-solve steer; eight scout batches;
Erdos931 variant, arxiv-1809.08324,
oeis-a191363, oeis-a302174, mse-4756846 and
oeis-a343973 candidates analysed first):
for every `1000000000 < n ≤ 1000002000`,
`n % 4 ≠ 0`, a representation
`n = x^4 + y^2 + 2*r*(r+1) + 1` (first
disjunct), by a 2000-entry witness table,
kernel-checked, plus an `n = y^2 + 1`
criterion and necessary witness bounds.
Full H1 untouched.
Crowding unverified; handoffs/reviews not
read or used; nothing submitted upstream.

Checked locally: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms`
standard only.

- Entry 369: `oeis-a014091.R1.H2` non-progress subcases (math, Lean) — Goldbach conclusion for even `1002 < n ≤ 5002` by kernel-checked 2000-entry witness table, criterion and necessary bounds; full H2 untouched, crowding unverified. [evidence](math/oeis-a014091.R1.H2/README.md)

- Entry 370: `mse-214319.R1.H1` non-progress subcases (math, Lean) — `2^n ≤ 7^n % 4^n` for even `4 ≤ n ≤ 4002` by kernel-checked 2000-entry powmod table, criterion and necessary conditions; full H1 untouched, crowding unverified. [evidence](math/mse-214319.R1.H1/README.md)

- Entry 371: `OeisA215926.conjecture_2.R1.H1.R1.H1.R2.H1` FULL proof (math, Lean) — hypotheses contradictory modulo `r` via sigma multiplicativity, conclusion vacuous; crowding unverified. [evidence](math/OeisA215926.conjecture_2.R1.H1.R1.H1.R2.H1/README.md)

- Entry 372: `OeisA234642.conjecture.R2.H2.R1.H2` non-progress subcases (math, Lean) — prime split `p`, `2t-p` for `2000 < t ≤ 4000` by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/OeisA234642.conjecture.R2.H2.R1.H2/README.md)

- Entry 373: `mo-65487.R3.H2` non-progress subcases (math, Lean) — sigma equation `sigma(2z-1)=3z` forces `z` even under odd-exponent criterion and for `z ≤ 2001` by kernel-checked factorisation table; full H2 untouched; crowding unverified. [evidence](math/mo-65487.R3.H2/README.md)

- Entry 374: `oeis-a306240.R1.H3` non-progress subcases (math, Lean) — every `n < 2000` is `x^6+y^3+z(z+1)+w(w+1)`, `x ≤ 2`, by kernel-checked witness table; full H3 untouched; crowding unverified. [evidence](math/oeis-a306240.R1.H3/README.md)

- Entry 375: `Erdos287.erdos_287.R2.H1` non-progress subcases (math, Lean) — prime `p` in `[N,2N]` with `(p+1)/2` prime for `79 ≤ N ≤ 2078`, by kernel-checked witness table; threshold `N₀ ≥ 79`; full H1 untouched; crowding unverified. [evidence](math/Erdos287.erdos_287.R2.H1/README.md)

- Entry 376: `oeis-a401145.R1.H2` non-progress subcases (math, Lean) — partition of even `n` with `n + product` prime for `4 ≤ n ≤ 2002`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a401145.R1.H2/README.md)

- Entry 377: `oeis-a282318.R1.H2` non-progress subcases (math, Lean) — prime plus squarefree non-prime summand for `300 < n ≤ 2300`, by kernel-checked semiprime witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a282318.R1.H2/README.md)

- Entry 378: `mse-4571438.R1.H2.R1.H2` non-progress subcases (math, Lean) — odd primes `p₁ p₂` with `q = 3(p₁-1)+p₂` for prime `30150 < q ≤ 32149`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/mse-4571438.R1.H2.R1.H2/README.md)

- Entry 379: `OeisA236998.conjecture_2.R1.H2` non-progress subcases (math, Lean) — `IsSquare (φ(k)·φ(n−k)+1)` with `0 < k`, `2k < n` for `5000 < n ≤ 7000`, by kernel-checked witness/factorisation-certificate table; full H2 untouched; crowding unverified. [evidence](math/OeisA236998.conjecture_2.R1.H2/README.md)

- Entry 380: `oeis-a157996.R1.H1.R1.H2` non-progress subcases (math, Lean) — primes `p₁ + 2 < p₂` with `q = 1 + p₁ + p₂` for prime `400 < q ≤ 2400`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a157996.R1.H1.R1.H2/README.md)

- Entry 381: `mse-5099977.R1.H2.R1.H2` non-progress subcases (math, Lean) — `k ≤ n` with `n + k` and `n * k + 1` prime for `1150 < n ≤ 3150`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/mse-5099977.R1.H2.R1.H2/README.md)

- Entry 382: `oeis-a185091.R2.H2.R1.H2` non-progress subcases (math, Lean) — odd multiple of 3, `10151 < N ≤ 22149`, `N = p + 2 * q` with `p q` prime, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a185091.R2.H2.R1.H2/README.md)

- Entry 383: `oeis-a190273.R1.H2` non-progress subcases (math, Lean) — prime `300 < p ≤ 2300`, `p * p1 = p1 + p2 + 1` with `p1 < p2` prime, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a190273.R1.H2/README.md)

- Entry 384: `oeis-a124867.R1.H2` non-progress subcases (math, Lean) — distinct primes `p < q < r`, `p + q + r = n` for `1017 < n ≤ 3017`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a124867.R1.H2/README.md)

- Entry 385: `mo-135608.R1.H2` non-progress subcases (math, Lean) — `8n+3=(2k-1)^2+2p`, `k>0`, `p` prime for `200 < n ≤ 2200`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/mo-135608.R1.H2/README.md)

- Entry 386: `oeis-a155114.R1.H2` non-progress subcases (math, Lean) — `n=p+fib i+2 fib j`, odd prime `p`, `i,j ≥ 1` for `300 < n ≤ 2300`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a155114.R1.H2/README.md)

- Entry 387: `oeis-a336701.R1.H1.R1.H2` non-progress subcases (math, Lean) — `sigma 1 k ≠ 4k+2` for even `2 ≤ k ≤ 2000`, by kernel-checked factorisation-certificate table; full H2 untouched; crowding unverified. [evidence](math/oeis-a336701.R1.H1.R1.H2/README.md)

- Entry 388: `oeis-a245305.R1.H2` non-progress subcases (math, Lean) — prime triple `4k+1, 4k+3, 6k+5`, `k > M`, for `1000 ≤ M ≤ 2999`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a245305.R1.H2/README.md)

- Entry 389: `oeis-a033631.R1.H2` non-progress subcases (math, Lean) — Sophie Germain prime `p > M` for `1000 ≤ M ≤ 2999`, by kernel-checked witness table; full H2 untouched; crowding unverified. [evidence](math/oeis-a033631.R1.H2/README.md)

- Entry 390: `OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H2` non-progress subcases (math, Lean) — `sigma_1(m^2)` does not divide `m^2*sigma_0(m^2)` for odd `15 ≤ m ≤ 2013`, by kernel-checked factorisation-certificate table; full H2 untouched; crowding unverified. [evidence](math/OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H2/README.md)

- Entry 391: `oeis-a190786.R1.H2` non-progress subcases (math, Lean) — `sigma_1(2m-1) ≠ 3m` for odd `m ≤ 1999`, by kernel-checked factorisation-certificate table; full H2 untouched; crowding unverified. [evidence](math/oeis-a190786.R1.H2/README.md)

- Entry 392: `Erdos366.erdos_366.R3.H1.R1.H2` assumed-definition structural result (math, Lean) — `Full 2 (B^2*Y) → Full 3 (B^3*Y^2)` under the standard k-full definition, explicitly non-progress for the posed target (`Nat.Full` definition unverified); crowding unverified. [evidence](math/Erdos366.erdos_366.R3.H1.R1.H2/README.md)

- Entry 393: `oeis-a100570.R1.H2` subcases (math, Lean) — `n = k^2 + p*q` with `p q` prime for odd `1025 ≤ n ≤ 5023`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a100570.R1.H2/README.md)

- Entry 394: `oeis-a263977.R1.H2` subcases (math, Lean) — prime `p` with `k^2 + p^2` prime for even `302 ≤ k ≤ 1300`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a263977.R1.H2/README.md)

- Entry 395: `oeis-a254690.R1.H2.R1.H2` subcases (math, Lean) — Goldbach pair with sexy-prime-bracketed difference for `450 < n ≤ 2450`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a254690.R1.H2.R1.H2/README.md)

- Entry 396: `oeis-a377224.R1.H2.R1.H2` subcases (math, Lean) — `25k²+y²+z²=20n+2` for `n%3=1`, `3000 < n ≤ 8998`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a377224.R1.H2.R1.H2/README.md)

- Entry 397: `oeis-a265652.R2.H2` subcases (math, Lean) — `4p+13q=r` for `r%26=1`, `4083 < r ≤ 56083`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a265652.R2.H2/README.md)

- Entry 398: `oeis-a127356.R2.H2` subcases (math, Lean) — `k^2+p` prime for prime `35000 < p ≤ 37000`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a127356.R2.H2/README.md)

- Entry 399: `mo-302465.R1.H2.R1.H1` subcases (math, Lean) — `128b+97 = w²+32y²+32z²` for `1 ≤ b ≤ 2000`, `b ≠ 40`, explicitly non-progress; crowding unverified. [evidence](math/mo-302465.R1.H2.R1.H1/README.md)

- Entry 400: `oeis-a283929.R1.H2` subcases (math, Lean) — `t + p·q = n` with `t` prime, `t±2` prime, `p < q` prime for `300 < n ≤ 2300`, explicitly non-progress; crowding unverified. [evidence](math/oeis-a283929.R1.H2/README.md)

- Entry 401: `sync-avoiding-word-2n-2` subcases (CS, Lean) — avoiding word ≤ reset length + 1 in general, full `2n-2` bound for `n = 2` every alphabet, own explicit automaton definitions, explicitly non-progress; crowding unverified. [evidence](cs/sync-avoiding-word-2n-2/README.md)

- Entry 402: `shear-relation-all-rationals` subcases (CS, Lean) — words in the two shears are injective for `l ≥ 1`, so any coincidence forces `l < 1`; explicit coincidences at `l = 1/2, 1/3, 2/3, 1/4`, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/shear-relation-all-rationals/README.md)

- Entry 403: `max-minimal-dominating-sets` subcases (CS, Lean) — the octahedron `K_{2,2,2}` has exactly 15 minimal dominating sets (exactly the 2-subsets), fibres characterise minimal dominating sets in disjoint copies, and `k` disjoint octahedra on `6k` vertices have exactly `15^k`, formalising the known lower bound, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/max-minimal-dominating-sets/README.md)

- Entry 404: `one-rule-srs-nonlooping` subcases (CS, Lean) — length-decreasing one-rule systems have no infinite rewrite sequence, equal-length systems over a finite alphabet loop whenever they run forever (a word repeats), and `l` a factor of `r` loops in one step, so a counterexample needs `|l| < |r|` with `l` not a factor of `r`, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/one-rule-srs-nonlooping/README.md)

- Entry 405: `similar-2x2-implies-sse` subcases (CS, Lean) — strong-shift-equivalence chain over `ℕ` is symmetric and trace-preserving, similarity with nonnegative conjugator `P` and nonnegative `A * P⁻¹` is a single step, permutation conjugation is a single step, and the unresolved-region pair `!![0,1;3,1]` / `!![1,1;3,0]` (`det = -3 < -2 tr`, `|det|` prime) is joined in one step, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/similar-2x2-implies-sse/README.md)

- Entry 406: `extremal-square-free-four-letters` subcases (CS, Lean) — inserting an absent letter anywhere preserves square-freeness (any alphabet), so a word missing a letter admits a square-free insertion, a counterexample must use every letter, four-letter words of length at most one admit an insertion, and an explicit length-20 word is square-free with exactly 18 valid insertions, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/extremal-square-free-four-letters/README.md)

- Entry 407: `firing-squad-five-states` subcases (CS, Lean) — cell i is quiescent at every time t < i, length-n and length-m evolutions agree at cell i while i + t + 2 < 2n, hence any rule synchronising every length n ≥ 2 for the first time does so at time at least 2n − 2, and at least three states are necessary, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/firing-squad-five-states/README.md)

- Entry 408: `sync-aperiodic-strong-n-1` subcases (CS, Lean) — in an aperiodic automaton any word acting bijectively acts as the identity, and the full n − 1 reset bound holds for n = 1 and n = 2 for every alphabet size, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/sync-aperiodic-strong-n-1/README.md)

- Entry 409: `primitive-words-not-cf` subcases (CS, Lean) — non-constant words of prime length are primitive, as are singletons and reversals of primitive words; constant words of length at least two and `w ++ w` are not, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/primitive-words-not-cf/README.md)

- Entry 410: `universal-gluing-smooth-words` subcases (CS, Lean) — derivative of a smooth word is smooth, empty-side gluing, and an explicit hard pair joined by a length-10 word, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/universal-gluing-smooth-words/README.md)

- Entry 411: `shuffle-square-two-cuts` subcases (CS, Lean) — at most four runs and one letter occurring exactly twice need at most two cuts, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/shuffle-square-two-cuts/README.md)

- Entry 412: `e-lions-grid` subcases (CS, Lean) — row sweep with n lions clears the n × n grid in n − 1 rounds, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/e-lions-grid/README.md)

- Entry 413: `rich-words-threshold-five` subcases (CS, Lean) — at most n + 1 distinct palindromic factors, reversal invariance, one new factor per rich extension, explicit rich square-free word length 21 over five letters, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/rich-words-threshold-five/README.md)

- Entry 414: `nonchalant-words-three-letters` subcases (CS, Lean) — absent-letter insertion preserves square-freeness, missing-letter Fin 3 word extendable, binary square-free length at most 3, eighth greedy word square-free, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/nonchalant-words-three-letters/README.md)

- Entry 415: `srs-aaa-babb` subcases (CS, Lean) — b-count invariant, length changes −3/+1, no infinite rewrite sequence from a word with at most two b's, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/srs-aaa-babb/README.md)

- Entry 416: `shannon-capacity-computable` subcases (CS, Lean) — strong-product independence, supermultiplicativity along squares, complete/edgeless cases, C5 square 5-set, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/shannon-capacity-computable/README.md)

- Entry 417: `e-queue-number-planar` subcases (CS, Lean) — n/2-queue layout for any n-vertex graph, nested matching lower bound, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/e-queue-number-planar/README.md)

- Entry 418: `e-track-number-planar` subcases (CS, Lean) — singleton-track n-layout, clique lower bound (complete graph exactly n), subgraph restriction, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/e-track-number-planar/README.md)

- Entry 419: `online-makespan-four-machines` subcases (CS, Lean) — quarter-load bound, list-scheduling 7/4 criterion, explicit 3/2 adversary, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/online-makespan-four-machines/README.md)

- Entry 420: `sylver-coinage-16` subcases (CS, Lean) — legal replies after 16, finiteness below 240 once 17 named, exact solver odd replies 3–15 lose, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/sylver-coinage-16/README.md)

- Entry 421: `g-thomasse-charbit` subcases (CS, Lean) — degree-sum identity, min in-degree bounds, tournament s=2 case, alpha-majority arcs oriented, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/g-thomasse-charbit/README.md)

- Entry 422: `greedy-superstring-ratio` subcases (CS, Lean) — merge length formula, two-string and fold-merge bounds, explicit ratio-3/2 family, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/greedy-superstring-ratio/README.md)

- Entry 423: `decision-tree-vs-degree` subcases (CS, Lean) — query-tree path invariance, sensitivity at most depth, constant/dictator depths, affine two-variable dependence, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/decision-tree-vs-degree/README.md)

- Entry 424: `apn-distance-one` subcases (CS, Lean) — APN equivalent to Sidon graph, one-point neighbour derivative-image avoidance, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/apn-distance-one/README.md)

- Entry 425: `sync-rank-conjecture` subcases (CS, Lean) — rank monotonicity, (n-r)^2 bound for r ≥ n-1 unless all letters bijective, sharp 4-state example, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/sync-rank-conjecture/README.md)

- Entry 426: `apn-permutation-dim8` subcases (CS, Lean) — APN derivative fibres exactly two, image half the group, injective derivative misses 0, no APN permutation in dimension 2, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/apn-permutation-dim8/README.md)

- Entry 427: `fractran-23-no323` subcases (CS, Lean) — 3/2 walk y+t=y0+3·evens, odd/even run scaling identities and 2^n divisibility, y≥0 first 10000 steps, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/fractran-23-no323/README.md)

- Entry 428: `pcp-three-pairs` subcases (CS, Lean) — length-sign no-solution, one-pair iff, first-pair comparability, unary mixed-sign solution, explicit length-49 solution, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/pcp-three-pairs/README.md)

- Entry 429: `legendre-pair-115` subcases (CS, Lean) — PAF invariances, row-sum ±1 necessity, odd autocorrelation for odd length, explicit pairs of lengths 3–13, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/legendre-pair-115/README.md)

- Entry 430: `apn-degree-n` subcases (CS, Lean) — top ANF coefficient equals xor of every derivative image, EA invariance, bijective top coefficient zero, dimension-two full-degree example, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/apn-degree-n/README.md)

- Entry 431: `crooked-nonquadratic` subcases (CS, Lean) — derivative periodicity, translation invariance, injective coset c=1, affine not crooked, dimension-two example, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/crooked-nonquadratic/README.md)

- Entry 432: `boolean-identity-implies-not-16` subcases (CS, Lean) — valid term contains x, single axiom contains both not and implies, ¬¬x valid but not a single axiom, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/boolean-identity-implies-not-16/README.md)

- Entry 433: `surjective-ca-dense-periodic` subcases (CS, Lean) — periodic points dense for identity, shift iterates and finite-iterate-identity maps, spatially periodic window extension, finite-ring surjectivity forces periodicity, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/surjective-ca-dense-periodic/README.md)

- Entry 434: `chvatal-sankoff-binary` subcases (CS, Lean) — common-subsequence characterisation of LCS length, pointwise append superadditivity, length bounds, monotonicity, reversal invariance, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/chvatal-sankoff-binary/README.md)

- Entry 435: `shuffle-squares-4-avoidable` subcases (CS, Lean) — shuffle-square parity necessities, distinct-letter words free, binary words of length ≥4 contain a shuffle-square factor, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/shuffle-squares-4-avoidable/README.md)

- Entry 436: `median-comparisons` subcases (CS, Lean) — median certification/uniqueness, win/loss counting bounds, explicit optimal strategies for 3 and 5 values, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/median-comparisons/README.md)

- Entry 437: `little-shift-equivalence-full-2-shift` subcases (CS, Lean) — shift-equivalence factorisation criterion, trace necessity at large powers, full 1×1 and 2×2 cases, irreducible 3×3 lag-2 example, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/little-shift-equivalence-full-2-shift/README.md)

- Entry 438: `pure-dejean-words-all` subcases (CS, Lean) — repetition-exponent monotonicity and factor heredity, periods add/multiply, below exponent 2 no equal adjacents, binary 7/4 maximum length 3, explicit ternary/quaternary threshold examples, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/pure-dejean-words-all/README.md)

- Entry 439: `s-combinator-word-problem` subcases (CS, Lean) — leaf-count monotonicity, normal-form classification, parallel-reduction diamond and confluence, uniqueness of normal forms, convertibility of normalising terms decided by normal forms, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/s-combinator-word-problem/README.md)

- Entry 440: `de-bruijn-minimum-discrepancy` subcases (CS, Lean) — discrepancy-bound monotonicity and length bound, run lower bound, explicit de Bruijn examples of discrepancy 3 for (3,2)/(4,2), 2 for (5,2), 3 for (3,3), own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/de-bruijn-minimum-discrepancy/README.md)

- Entry 441: `anti-recurrence-bounded` subcases (CS, Lean) — A-gap at least kτ, discrepancy drops at most 1 per step, linear lower bound, B-gap upper bound, exact rank identity for the discrepancy, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/anti-recurrence-bounded/README.md)

- Entry 442: `single-axiom-implication-negation-21` subcases (CS, Lean) — candidate axiom is a tautology, derivability (substitution + modus ponens) is sound, weakening `CpCqp` derivable by explicit condensed-detachment derivation, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/single-axiom-implication-negation-21/README.md)

- Entry 443: `two-rule-termination` subcases (CS, Lean) — decreasing-measure / length-reducing / letter-weight termination criteria, length-preserving repeat over a finite alphabet, explicit growing and looping nonterminating systems, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/two-rule-termination/README.md)

- Entry 444: `efx-existence-additive` subcases (CS, Lean) — envy-free ⇒ EFX ⇒ EF1, bundles of at most one good, existence when m ≤ n, disjoint supports and one agent, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/efx-existence-additive/README.md)

- Entry 445: `binary-q-fano-plane` subcases (CS, Lean) — counting bound 381, exact-cover equality case, point degree 21, pair-counting bound, classical Fano plane, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/binary-q-fano-plane/README.md)

- Entry 446: `path-query-determinacy-union-views` subcases (CS, Lean) — composition `q_{a+b} = q_a ∘ q_b`, singleton view determines multiples, residue-complete and long-view obstructions, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/path-query-determinacy-union-views/README.md)

- Entry 447: `conjunctive-complement-closure` subcases (CS, Lean) — derivation monotonicity, closure under union and intersection, finite/empty/full languages conjunctive, complement closure for finite complement, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/conjunctive-complement-closure/README.md)

- Entry 448: `e-lis-stream` subcases (CS, Lean) — LIS bounds, deterministic streaming state must distinguish factor-2-separated prefixes, injective on `range (3^k)`, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/e-lis-stream/README.md)

- Entry 449: `kolakoski-complement` subcases (CS, Lean) — complement keeps run lengths, finite self-describing words only `[]`/`[1]`, complement of a Kolakoski prefix is not a swapped-start prefix, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/kolakoski-complement/README.md)

- Entry 450: `ufa-complement-exponential` subcases (CS, Lean) — subset-construction complement DFA with `2^n` states is unambiguous, fooling-set state lower bound, deterministic complement by flipping acceptance, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/ufa-complement-exponential/README.md)

- Entry 451: `sort-23-elements` subcases (CS, Lean) — counting bound formalised: correct sorting decision tree has depth at least 75 for 23 elements, Ford–Johnson count 76, own explicit definitions, explicitly non-progress; crowding unverified. [evidence](cs/sort-23-elements/README.md)

- Entry 452: `e-topp46-3d-orth-2bend` subcases (CS, Lean) — two bends always join two grid points, one bend iff shared coordinate, six directions force degree at most 6, own explicit definitions, explicitly non-progress; GitHub exact-ID/title search: non-duplicate, no proof on main by path metadata. [evidence](cs/e-topp46-3d-orth-2bend/README.md)

- Entry 453: `positional-nash-reachability-games` subcases (CS, Lean) — deviation-reachability characterisation, no profitable deviation for deterministic games or a player owning no vertex, equilibria in deterministic/start-in-all-targets cases, own explicit definitions, explicitly non-progress; GitHub exact-ID/title search: no exact-ID PR, upstream variant proof path, crowded at variant level. [evidence](cs/positional-nash-reachability-games/README.md)

- Entry 454: `positivity-order-6` subcases (CS, Lean) — nonneg/positive coefficients give positivity, closure under sum/scalar/shift, order-one geometric criterion, eventually-periodic finite check, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos, code mirrors only, non-duplicate not crowded. [evidence](cs/positivity-order-6/README.md)

- Entry 455: `vass5-elementary` subcases (CS, Lean) — translation invariance, transition/coverability monotonicity, sign-definite and empty cases, dimension-one semigroup characterisation with gcd obstruction, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos, code mirrors only, non-duplicate not crowded. [evidence](cs/vass5-elementary/README.md)

- Entry 456: `two-connected-polyominoes-translations` subcases (CS, Lean) — translate cardinality/disjointness, connectedness preserved, tiling counting and colouring invariants, bounded tiling decidable, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos, code mirrors only, non-duplicate not crowded. [evidence](cs/two-connected-polyominoes-translations/README.md)

- Entry 457: `eppa-finite-tournaments` subcases (CS, Lean) — singleton partial automorphisms, outdegree preserved, EPPA witness vertex-transitive on image, EPPA for ≤2 vertices via directed 3-cycle, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos, code mirrors only, non-duplicate not crowded. [evidence](cs/eppa-finite-tournaments/README.md)

- Entry 458: `atsp-subtour-factor-two` subcases (CS, Lean) — tour indicator subtour-feasible, feasible-cost lower bound, n=3 convex-combination ratio 1, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos, upstream variant proof path, crowded at variant level. [evidence](cs/atsp-subtour-factor-two/README.md)

- Entry 459: `restricted-chase-termination-guarded-multihead` subcases (CS, Lean) — satisfaction/step monotonicity, satisfied trigger never re-applicable, bounded-instance termination, guarded triggers finite, chain rule always applicable, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos/title, code mirrors only, non-duplicate not crowded. [evidence](cs/restricted-chase-termination-guarded-multihead/README.md)

- Entry 460: `word-equations-in-np` subcases (CS, Lean) — evaluation/substitution, satisfiability backwards under substitution, Xa=aX forces X=aⁿ, bounded-certificate checking and length bound, length obstruction, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos/title, code statements/mirrors only, non-duplicate not crowded. [evidence](cs/word-equations-in-np/README.md)

- Entry 461: `one-relation-monoid-word-problem` subcases (CS, Lean) — replacement equality is an equivalence/congruence, length and letter-count invariants, directed length monotonicity, degenerate relation, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos/title, code mirrors/data only, non-duplicate not crowded. [evidence](cs/one-relation-monoid-word-problem/README.md)

- Entry 462: `shellsort-worst-case-pratt` subcases (CS, Lean) — h-sortedness implies k*h-sortedness, 1-sortedness is pairwise sortedness, run ending in gap 1 ends sorted, Pratt gap examples/coprimality/exponent bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 PRs/issues/repos/title, code mirrors/data only, non-duplicate not crowded. [evidence](cs/shellsort-worst-case-pratt/README.md)

- Entry 463: `cfg-multiplicity-equivalence` subcases (CS, Lean) — multiplicity equivalence is an equivalence relation, implies equal languages, unambiguous grammars equivalent iff same language, Catalan-count vs count-one grammars share a+ but differ on aaa, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code variant proof path upstream, crowded at variant level. [evidence](cs/cfg-multiplicity-equivalence/README.md)

- Entry 464: `unambiguous-cfg-equivalence` subcases (CS, Lean) — language equivalence is an equivalence relation, under the unambiguity promise it coincides with count equivalence, bounded agreement does not imply equivalence, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 9 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/unambiguous-cfg-equivalence/README.md)

- Entry 465: `cqa-primary-key-dichotomy` subcases (CS, Lean) — repairs exist and contain any given fact, consistent instance is its unique repair so certainty collapses there, fact certain iff key group singleton, unequal self-join never possible, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 9 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/cqa-primary-key-dichotomy/README.md)

- Entry 466: `one-rule-srs-termination-decidable` subcases (CS, Lean) — letter-weight certificate (in particular |r| < |l|) proves termination, l a factor of r proves non-termination, certificates mutually exclusive, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 11 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/one-rule-srs-termination-decidable/README.md)

- Entry 467: `sync-test-subquadratic` subcases (CS, Lean) — synchronizing iff every pair merges, reset word length ≤ n·B from pair-merging bound B, unmergeable-pair/bijective obstructions, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 10 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/sync-test-subquadratic/README.md)

- Entry 468: `bounded-cfl-inherent-ambiguity-decidable` subcases (CS, Lean) — polynomial growth (n+1)^k for k-block bounded languages, subset closure, unrestricted parse types make inherent ambiguity impossible while finite parse types make it exactly infinitude, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 9 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/bounded-cfl-inherent-ambiguity-decidable/README.md)

- Entry 469: `e-topp64-polycube-unfold` subcases (CS, Lean) — face-count formula faces + directed internal adjacencies = 6·cubes, directed internal count even, at least six surface faces, injective net square-count/grid bound, Euler consequence, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 10 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/e-topp64-polycube-unfold/README.md)

- Entry 470: `tcs500-4968-do-nonlinear-binary-codes-have-a-strictl` subcases (CS, Lean) — Hamming bound for distance ≥3, Singleton subset bound, linear size a power of two, linear length-9 distance-4 codes ≤16 words versus explicit nonlinear 20-word code, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 10 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/tcs500-4968-do-nonlinear-binary-codes-have-a-strictl/README.md)

- Entry 471: `transitive-ca-mixing` subcases (CS, Lean) — mixing implies transitivity for sets and cylinders, discrete mixing impossible with two distinct points, cyclic successor transitive, shift and complement-shift cylinder-mixing, identity and pointwise complement not cylinder-transitive, radius-1 CA locality, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 11 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/transitive-ca-mixing/README.md)

- Entry 472: `e-ccv-nc` subcases (CS, Lean) — comparator gates are identity-or-swap so circuits permute input values and preserve true-wire count, evaluation monotone, monotone thresholds commute with evaluation, 0–1 principle with 3-wire sorting network sorting any linear order, output after L gates depends on at most 2L+1 input wires, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/repos/title, code 9 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/e-ccv-nc/README.md)

- Entry 473: `hypergraph-dualization` subcases (CS, Lean) — transversals upward closed, edge-union transversal iff no empty edge, every transversal contains a minimal one, private-edge characterisation, minimal transversal size at most number of edges, singleton forcing, union criterion, antichain, blocker duality for (minimal) edges, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title, code 16 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/hypergraph-dualization/README.md)

- Entry 474: `e-coloring-sqrt-delta` subcases (CS, Lean) — colour avoidance/list version, greedy step, properness under edge removal and injective relabelling, clique colour lower bound, K_{Δ+1} proper colouring bijective, LOCAL view locality, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 8 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/e-coloring-sqrt-delta/README.md)

- Entry 475: `e-mdt-complexity` subcases (CS, Lean) — walk cost at least direct distance, dilation at least 1 forced, concatenation, edge-addition monotonicity, complete graph dilation 1, scaling, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/e-mdt-complexity/README.md)

- Entry 476: `g-flip-maxcut-smoothed-poly` subcases (CS, Lean) — flip-gain identity, local optimum at least half total ordered weight, existence, ε-gain run bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 8 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/g-flip-maxcut-smoothed-poly/README.md)

- Entry 477: `g-msa-sum-of-pairs-below-two` subcases (CS, Lean) — ordered sum-of-pairs/centre bounds, some centre k·S_c ≤ SP, triangle SP ≤ 2k·S_c, column mismatch criteria, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo no proofs/ path, non-duplicate not crowded. [evidence](cs/g-msa-sum-of-pairs-below-two/README.md)

- Entry 478: `g-ip-proximity-delta-minus-1` subcases (CS, Lean) — proximity monotonicity/invariance/perturbation, rounding within < 1, one-dimensional optimum within a − 1, tight Δ = 2 shape, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 19 hits path/repo with upstream variant proofs/ paths, crowded at variant level. [evidence](cs/g-ip-proximity-delta-minus-1/README.md)

- Entry 479: `type-ii-code-72` subcases (CS, Lean) — xor weight formula, even weight from self-orthogonality, doubly-even preservation, extremal length-72 weights zero/all-ones/doubly-even 16–56, [8,4,4] rows, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 15 hits path/repo with upstream variant proof path, crowded at variant level. [evidence](cs/type-ii-code-72/README.md)

- Entry 480: `e-local-subquadratic-colouring` subcases (CS, Lean) — proper/injective colourings, independent colour classes, clique bound, greedy Δ+1 step, palette arithmetic Δ+1 ≤ Δ² < Δ³, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 9 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-local-subquadratic-colouring/README.md)

- Entry 481: `e-topp29-ham-tetra` subcases (CS, Lean) — Hamiltonian path length/reversal, independent-set bound 2|S| ≤ T + 1, dual edges ≤ 2T, face-count I = 2T − m + 2 and cyclomatic T − m + 3, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-topp29-ham-tetra/README.md)

- Entry 482: `e-one-vs-two-cycles` subcases (CS, Lean) — degree two and equal vertex counts in both instances, two-cycle component invariant with no cross walk, one-cycle full reachability, interval injectivity and ball card 2r + 1, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 8 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-one-vs-two-cycles/README.md)

- Entry 483: `g-price-of-stability-undirected-constant` subcases (CS, Lean) — exact potential identity for fair cost sharing, potential minimiser is Nash, pure Nash existence, player costs sum to social cost, harmonic `H n` price-of-stability bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 11 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/g-price-of-stability-undirected-constant/README.md)

- Entry 484: `tcs500-7265-deterministic-polynomial-time-constructi` subcases (CS, Lean) — prime of every bit length n ≥ 2 exists (Bertrand), none of bit length 1, bit length unique, search interval exactly 2^(n-1) candidates, least prime of each bit length, Euclid prime, factorial composite runs, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 9 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/tcs500-7265-deterministic-polynomial-time-constructi/README.md)

- Entry 485: `g-learn-juntas-uniform` subcases (CS, Lean) — dependence monotone, empty dependence iff constant, dictator/AND/parity juntas, flipping irrelevant coordinates, restriction determination, at most 2^(2^|S|) functions depending only on S, 0-juntas exactly constants, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/g-learn-juntas-uniform/README.md)

- Entry 486: `g-smallest-grammar-constant` subcases (CS, Lean) — trivial grammar size linear, pair-rule size twice rule count, straight-line step length at most 2^idx, doubling program generates a^(2^k) in k+1 steps, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 12 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/g-smallest-grammar-constant/README.md)

- Entry 487: `e-lll-loglog` subcases (CS, Lean) — counting union bound and averaging for bad events, symmetric LLL criterion forces p*(d+1) ≤ 1/2, log-log round scale, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 1 open upstream review issue exact ID in title (title seen, nothing used), all-GitHub exact-ID 0, exact-title 0, repositories 0, code 14 hits path/repo, no proofs/ path, crowded at variant/review level upstream; desk outage, no lease/notes. [evidence](cs/e-lll-loglog/README.md)

- Entry 488: `dnf-deterministic-relative-counting` subcases (CS, Lean) — union bound, single-term lower bound, exact two-term inclusion–exclusion, disjoint exactness, Karp–Luby coverage identity, term count 2^(n-|s|), relative-approximation zero obstruction, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo, no proofs/ path, non-duplicate not crowded; desk outage, no lease/notes. [evidence](cs/dnf-deterministic-relative-counting/README.md)

- Entry 489: `sync-cardoso-subset-bound` subcases (CS, Lean) — word action on finsets, image monotonicity, pair-merge criterion, merging strictly shrinks image, reduction-step bound (|S|−1)·L, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 12 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/sync-cardoso-subset-bound/README.md)

- Entry 490: `g-lz77-linear-pattern-matching` subcases (CS, Lean) — occurrence definition, copy transfer for secondary occurrences, source-chain termination, phrase count z≤n, at most m−1 starts crossing any boundary, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/g-lz77-linear-pattern-matching/README.md)

- Entry 491: `e-misr-ptas` subcases (CS, Lean) — rectangle overlap basics, overlap iff common interior point, Helly common point for pairwise-overlapping families, independent/pairwise families meet in at most one, maximal independent subfamilies, interval-case x-separation, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 13 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-misr-ptas/README.md)

- Entry 492: `mansour-conjecture` subcases (CS, Lean) — Fourier characters/coefficients, flip-invariance coefficient vanishing, depending only on U kills coefficients outside U, term width bounds exact Fourier degree, tail mass antitone and zero beyond |U|/n, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 20 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/mansour-conjecture/README.md)

- Entry 493: `e-det-exact-matching` subcases (CS, Lean) — bipartite/permutation red-count bound, red+blue = m, colour-swap complement, extremal counts force all matched edges red/blue, monotonicity, relabelling invariance, min/max existence, achievable-count gap example at m=2, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 13 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-det-exact-matching/README.md)

- Entry 494: `e-stream-reach` subcases (CS, Lean) — reachability as reflexive-transitive closure, monotonicity in the edge set, reversed-graph reachability, bounded-step reachability with monotone/adding budgets, two-layer reachability iff a coordinate is selected by both halves, one-pass indexing lower bound (recoverable summary at least 2^k values, b-bit state forces k ≤ b), own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 31 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-stream-reach/README.md)

- Entry 495: `g-pac-learn-dfa-uniform` subcases (CS, Lean) — DFA run splits over concatenation, state equivalence preserved by transitions with distinguishing continuations, pairwise distinguished strings at most n (Myhill–Nerode shadow), exact DFA class count n·n^(n|σ|)·2^n with labelling bound and unrealisable labelling, shortest distinguishing word, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 8 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/g-pac-learn-dfa-uniform/README.md)

- Entry 496: `e-det-mis-log` subcases (CS, Lean) — independent-set insertion/union characterisations, maximal iff independent and dominating, every independent set extends to a maximal one, strict local minima of an identifier labelling form an independent set with a global minimum always joining (one parallel greedy round), clique bound at most one, edgeless maximal set is everything, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 10 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/e-det-mis-log/README.md)

- Entry 497: `reversible-3-states-fewer-600` subcases (CS, Lean) — backward determinism of a partial reversible step lifts to every number of steps (distinct configurations never merge), periodic orbits, injective binary block encoding forces `s ≤ 2^b` so counts above 512 need 10-bit blocks and 3 states do not fit in 1 bit, exactly `3*s` state–symbol keys, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 1 open upstream review title with exact ID seen (no body read, nothing used), all-GitHub exact-ID/title/repositories 0, code 10 hits path/repo, no proofs/ path, crowded at review level upstream. [evidence](cs/reversible-3-states-fewer-600/README.md)

- Entry 498: `e-worst-case-triangulation-dilation` subcases (CS, Lean) — every polygonal path costs at least the direct distance so dilation is at least 1, direct edge ratio exactly 1, adding edges preserves paths, translation/reflection/scaling invariance, finite minimum exists, uniform bound bounds the supremum, square forces dilation √2, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 13 hits path/repo including variant proof paths .R1.H1/.R1.H2 upstream, crowded/duplicate at variant level. [evidence](cs/e-worst-case-triangulation-dilation/README.md)

- Entry 499: `subgroup-membership-sl3z` subcases (CS, Lean) — determinant-one matrices closed under identity, multiplication and adjugate inverse, elementary and Heisenberg matrices in SL(3, ℤ) with product law, simple-root commutator is the long-root elementary matrix, level-m congruence condition closed and decidable, generated subgroup monotone, stays in SL(3, ℤ), contains generator powers, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact PRs/issues/title/repositories, code 9 hits path/repo, no proofs/ path, non-duplicate not crowded. [evidence](cs/subgroup-membership-sl3z/README.md)

- Entry 500: `reset-word-in-nc` subcases (CS, Lean) — reset words persist under appending/prepending, constant letter resets in one step, no reset word under bijective letters, merging shrinks image, quantitative pair-merging criterion giving reset length at most (n−1)L, shortest reset word exists, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open review issue title with exact ID and sketch fragment seen (no body read, nothing used), all-GitHub 0 exact, code 10 hits path/repo, no proofs/ path, crowded at review level. [evidence](cs/reset-word-in-nc/README.md)

- Entry 501: `two-head-two-way-nondeterminism` subcases (CS, Lean) — head movement at most one cell per step and at most k cells in k steps, deterministic runs exactly iterates and unique, head-swap symmetry, stationary second head, configuration count at most |Q|(n+2)², shortest accepting run, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 13 hits path/repo including variant proof paths .R1.H1/.R2.H1 upstream, crowded/duplicate at variant level. [evidence](cs/two-head-two-way-nondeterminism/README.md)

- Entry 502: `g-tree-edit-distance-quadratic` subcases (CS, Lean) — preorder-encoding edit distance: empty/self values, upper bound sum of sizes, length- and label-count-difference lower bounds, common head/suffix monotonicity, root relabel at most one, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 8 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/g-tree-edit-distance-quadratic/README.md)

- Entry 503: `e-dfs-nc` subcases (CS, Lean) — DFS tree as parent function with depth labelling: parent iteration drops depth by step count, root reached in exactly depth steps, no cycles, ancestor relation reflexive/transitive/antisymmetric, root ancestor of all, reachability along parent edges, interval nesting, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 11 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-dfs-nc/README.md)

- Entry 504: `e-pm-nc` subcases (CS, Lean) — perfect matching as fixed-point-free involutive partner function: partner map bijective, matched pairs have exactly two vertices, vertex count even so odd-order graphs have none, uniqueness under degree-one adjacency, composition of two matchings fixes exactly shared-edge vertices, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 11 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-pm-nc/README.md)

- Entry 505: `e-congest-sssp` subcases (CS, Lean) — Bellman labellings lower-bound every walk cost from the source, flooding reachability within R rounds is a walk of at most R hops (monotone, zero rounds iff source equals target), path vertex n needs exactly n rounds so the diameter term is unavoidable, injective b-bit encodings distinguish at most 2^b values, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 8 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-congest-sssp/README.md)

- Entry 506: `b2-tcs-6728` subcases (CS, Lean) — colour classes of a proper colouring are independent, a clique forces that many colours, independent sets of size at most a force n ≤ |C|·a, exactly 2^n vertex subsets, at most k^n colourings, edgeless/complete extremes, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 9 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/b2-tcs-6728/README.md)

- Entry 507: `smooth-words-complexity` subcases (CS, Lean) — trimming run lengths changes length/sum by at most two and is reversible up to optional leading/trailing 1s, run lengths sum to word length, derivative length between (n-2)/2 and n with entry sum between n-2 and n, derivative of smooth is smooth, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/smooth-words-complexity/README.md)

- Entry 508: `e-set-agreement-registers` subcases (CS, Lean) — decision-value counting/collision bounds, constant and solo extremes, first-write register pigeonhole, bound arithmetic at k=1/n-1/n, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 8 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-set-agreement-registers/README.md)

- Entry 509: `e-telephone-broadcast-approx` subcases (CS, Lean) — per-round doubling of informed set, `n ≤ 2^t` lower-bound shadow, shared-caller pigeonhole, walk-distance bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-telephone-broadcast-approx/README.md)

- Entry 510: `b2-tcs-6586` subcases (CS, Lean) — collision-free slot bound and forced collision, table lookup correctness/no false positives, encoding and binary-probe counting bounds, displacement preserving collisions, abstract key–slot bijection, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 9 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/b2-tcs-6586/README.md)

- Entry 511: `e-planar-3ec` subcases (CS, Lean) — proper 3-edge-colouring forces degree ≤ 3, colour classes are matchings with 2·|class| ≤ |V| hence 2·|E| ≤ 3·|V|, at-most-two-neighbours extension step, restriction/relabelling, explicit K₄ colouring, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-planar-3ec/README.md)

- Entry 512: `co-context-free-period-growth` subcases (CS, Lean) — order invariant under inverse/conjugation, `orderOf (x^n) ∣ orderOf x`, exactly `orderOf x` distinct powers, commuting periods combine by lcm and multiply when coprime, uniform period bound `B` gives exponent `B !`, finite-group `orderOf x ∣ |G|`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/co-context-free-period-growth/README.md)

- Entry 513: `g-edit-distance-constant-polylog` subcases (CS, Lean) — exact DP Levenshtein distance: nil cases, head delete/insert at most one, free equal-head match, `ed a a = 0`, length-difference lower bound, `ed a b = 0 ↔ a = b`, symmetry, `ed a b ≤ max` length, block inequality `ed (a++c) (b++d) ≤ ed a b + ed c d`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/g-edit-distance-constant-polylog/README.md)

- Entry 514: `g-planted-clique` subcases (CS, Lean) — planting a clique on `P` makes `P` a clique and only adds edges, degrees never decrease and reach at least `|P| - 1` inside `P`, clique degree sum at least `|S|(|S| - 1)`, clique/independent intersection at most one, strict degree separation identifies `P`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/g-planted-clique/README.md)

- Entry 515: `e-det-dyn-conn` subcases (CS, Lean) — insertion never destroys and deletion never creates reachability, one inserted edge merges at most its two endpoint components (exact characterisation; already-connected pair changes nothing), bounded-step reachability composes and doubles, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-det-dyn-conn/README.md)

- Entry 516: `e-volume-randomized-gap` subcases (CS, Lean) — tower/log* scale, √log–log gap scale nonempty, ball-volume growth, parity query adversary, decreasing priority chains, error amplification, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 9 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-volume-randomized-gap/README.md)

- Entry 517: `identity-problem-sl3z` subcases (CS, Lean) — identity words, finite order/singleton characterisation, homomorphism obstruction, bounded search, inverse pairs/conjugation, determinant obstruction, unipotent powers, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 9 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/identity-problem-sl3z/README.md)

- Entry 518: `e-freezetag-ratio` subcases (CS, Lean) — source-distance lower bound for parent schedules, makespan domination, awake-count doubling, coincident/line cases, lower-bound-constant arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 1 exact-ID open review issue (title only seen, nothing used), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/e-freezetag-ratio/README.md)

- Entry 519: `splay-sequential-constant` subcases (CS, Lean) — rotations preserve inorder/size, depth-to-root rotation count, total-cost depth bounds, sequential distinct keys, quadratic static chain depth, known-constant arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 11 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/splay-sequential-constant/README.md)

- Entry 520: `g-frank-wolfe-constant` subcases (CS, Lean) — step size in (0,1], one-step recurrence shadow, duality-gap optimality, classical O(1/t) bound from recurrence, segment example, convex update, known-constant arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/g-frank-wolfe-constant/README.md)

- Entry 521: `deterministic-separability-timed` subcases (CS, Lean) — separator algebra, overlap and untimed-projection obstructions, threshold separation of finite timestamp sets, deterministic automaton complementation, clock delay/reset arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 8 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/deterministic-separability-timed/README.md)

- Entry 522: `ranking-general-graphs` subcases (CS, Lean) — matching cardinality bounds, greedy extension step, maximal-matching half bound, rankings count, online growth/monotonicity, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open exact-ID review issue (title only seen, disclosed, nothing used), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/ranking-general-graphs/README.md)

- Entry 523: `e-byz-line-search` subcases (CS, Lean) — two agreeing claims certify the target, one claim never does, unit-speed/excursion/confirmation lower bounds, 2/1 side split, doubling cost, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 11 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-byz-line-search/README.md)

- Entry 524: `e-deg3-emst-ratio` subcases (CS, Lean) — restriction cannot lower optimum, ratio arithmetic, tree degree counting, abstract star lower bound, chord/dot relation, centre-plus-square example, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 1 exact-ID open review title seen/disclosed, code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/e-deg3-emst-ratio/README.md)

- Entry 525: `kolakoski-recurrent` subcases (CS, Lean) — complement-letter arithmetic, runs of length at most two, block occurrence/recurrence basics, binary encoding bound, run-expansion bounds, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate. [evidence](cs/kolakoski-recurrent/README.md)

- Entry 526: `explicit-vertex-expanders` subcases (CS, Lean) — neighbourhood/boundary counting, expansion size restriction, degree bound, clique/pair loss forcing `k + 1 ≤ d`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 12 hits path/repo, no proofs/ path, non-duplicate. [evidence](cs/explicit-vertex-expanders/README.md)

- Entry 527: `e-rect-delaunay-chromatic` subcases (CS, Lean) — rectangle Helly common point, clique colour bound, colour-class counting, greedy avoidance, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open exact-ID review title seen (disclosed, nothing used), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/e-rect-delaunay-chromatic/README.md)

- Entry 528: `g-weighted-data-selection-2-2-3` subcases (CS, Lean) — weighted mean between data bounds, variance factor at least 1/|s|, subset-uniform factor 1/m, weighted squared-error decomposition, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open exact-ID review title seen (disclosed, nothing used), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/g-weighted-data-selection-2-2-3/README.md)

- Entry 529: `e-triangle-almost-linear` subcases (CS, Lean) — triangle iff an edge has a common neighbour, degree bound/sum, two-colouring excludes triangles, orientation pair-check shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-triangle-almost-linear/README.md)

- Entry 530: `e-polygrid-steinitz` subcases (CS, Lean) — box counting `(B+1)^3`, determinant/volume shadow, convex coordinate bounds, Euler/face arithmetic, moment-curve bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 10 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-polygrid-steinitz/README.md)

- Entry 531: `e-emst-3d` subcases (CS, Lean) — abstract weight/exchange (cut shadow), minimum crossing edge (Prim shadow), minimum candidate tree, diameter bound, complete-graph pair count, metric/translation basics, 1-D gap telescoping, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 11 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/e-emst-3d/README.md)

- Entry 532: `superlinear-circuit-lower-bound` subcases (CS, Lean) — function/description counting (Shannon shadow, non-explicit), restriction basics, depth-capacity monotonicity, `31n < 40n < n^2` constants arithmetic, gate-elimination scale shadow, parity/all-true anchors, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open review title claiming proved externally (title only seen, disclosed, nothing used), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/superlinear-circuit-lower-bound/README.md)

- Entry 533: `seese-conjecture` subcases (CS, Lean) — labelled-graph shadows of union/join/relabel, label-class partition, at most `2^k` neighbourhood profiles with pigeonhole, `k^n`/`2^n`/`2^q` counting and type pigeonhole, complement basics, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: 0 exact, code 14 hits path/repo, no proofs/ path, non-duplicate, not crowded. [evidence](cs/seese-conjecture/README.md)

- Entry 534: `anti-recurrence-automatic` subcases (CS, Lean) — trace/slope arithmetic, term bounds and discrepancy window, strict increase, complement counting, finite-range/pattern shadows, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: upstream 1 open review title claiming full conjecture proved (title only, disclosed), code 10 hits path/repo, no proofs/ path, review-crowded. [evidence](cs/anti-recurrence-automatic/README.md)

- Entry 535: `knuth-mod3-conjecture` subcases (CS, Lean) — weight/residue basics, permutation invariance, full sensitivity, restriction residue shift, fibre partition summing to `2^n`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, code 9 hits path/repo, no `proofs/` path. [evidence](cs/knuth-mod3-conjecture/README.md)

- Entry 536: `g-pmms-approximation-constant` subcases (CS, Lean) — additive bundle value, two-agent maximin value attained/nonnegative/at most half the total, exact two-agent split, half-of-pair exact pairwise bound, approximation monotonicity, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded (exact-ID review title claiming a new bound seen, nothing used), code 10 hits path/repo, no `proofs/` path. [evidence](cs/g-pmms-approximation-constant/README.md)

- Entry 537: `e-topp16-polygonizations` subcases (CS, Lean) — ordering count `Nat.factorial n` bounding any family counted among orderings, reversal involution, pair/diagonal count doubling identities, factorial growth bounds, segment midpoint and parallelogram-diagonal basics, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, code 11 hits path/repo, no `proofs/` path. [evidence](cs/e-topp16-polygonizations/README.md)

- Entry 538: `b2-tcs-0771` subcases (CS, Lean) — bag-width monotonicity, clique-in-bag width lower bound, width zero forces no loopless edge, one-bag decomposition at width `|V| - 1`, restriction/subgraph monotonicity, path edge bags width one, `k × k` grid square-root width scale, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, code 8 hits path/repo, no `proofs/` path. [evidence](cs/b2-tcs-0771/README.md)

- Entry 539: `mix-not-indexed` subcases (CS, Lean) — MIX closure under concatenation/reversal/permutation/relabelling, length `3 * n` with equal counts, block word `0^n 1^n 2^n` in MIX and `0^j 1^i 2^i` in MIX iff `j = i`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded (variant proof paths on upstream main, path metadata only), code 13 hits path/repo. [evidence](cs/mix-not-indexed/README.md)

- Entry 540: `decision-tree-vs-block-sensitivity` subcases (CS, Lean) — block-flip involution, disjoint blocks ≤ `n`, sensitive coordinates/blocks meet every certificate (`s ≤ C` and `bs ≤ C` shadows), AND/OR/parity sensitivity, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded (variant proof path on upstream main, path metadata only), code 12 hits path/repo. [evidence](cs/decision-tree-vs-block-sensitivity/README.md)

- Entry 541: `e-topp38-compatible-tri` subcases (CS, Lean) — noncrossing families restrict and intersect, common edges ≤ either family, crossing pairs ≤ product of sizes, maximal family contains every noncrossing segment, flip preserves cardinality, edge/triangle/diagonal counting, degree ≤ 5 vertex, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded (variant proof path on upstream main, path metadata only), code 15 hits path/repo. [evidence](cs/e-topp38-compatible-tri/README.md)

- Entry 542: `sync-merge-given-state-linear` subcases (CS, Lean) — runs compose over concatenation, merging reflexive/symmetric/persistent under extension, word images ≤ n and monotone shrinking, small image forces a merged pair, merging all pairs iff image ≤ 1, off-diagonal pairs ≤ n², shortest merging word with no merging proper prefix, scaled window 16n < 3n², own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded (one exact-ID open review title claiming refutation, title only seen), code 10 hits path/repo. [evidence](cs/sync-merge-given-state-linear/README.md)

- Entry 543: `e-dyn-matching` subcases (CS, Lean) — matching size ≤ left/right vertex counts, free-endpoint edge insertion (greedy repair) and matched-edge deletion change size by one, maximal matching at least half any other matching, constants 1/2 < 2−√2 < 3/5 < 1, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded (one exact-ID open review title, title only seen), code 10 hits path/repo. [evidence](cs/e-dyn-matching/README.md)

- Entry 544: `e-incr-topo` subcases (CS, Lean) — no self-loops/2-cycles under a topological order, positions increase along paths, forward-edge insertion preserves the order, backward insertion into a reaching vertex makes an order impossible, affected region inside the position window and empty for forward insertions, source/sink existence, interval position counting, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, code 10 hits path/repo. [evidence](cs/e-incr-topo/README.md)

- Entry 545: `sync-eulerian-half-square` subcases (CS, Lean) — runs compose, reset words persist under extension, empty word resets only a subsingleton, injective letters never merge, shortest reset word ends in a non-injective letter, indegrees sum to n·|A|, Eulerian predecessor existence, fibre/image bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded (exact-ID review title claiming conjecture refuted, title only), code 11 hits path/repo. [evidence](cs/sync-eulerian-half-square/README.md)

- Entry 546: `e-flip-3d` subcases (CS, Lean) — tetrahedron face/edge counts, choose-4 bound, face-incidence double counting, Euler boundary arithmetic, flips symmetric/irreflexive changing count by one and flipping parity, volume and vertex-set preservation, reachability an equivalence relation, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, no proof on main by path metadata. [evidence](cs/e-flip-3d/README.md)

- Entry 547: `integer-mult-linear-circuits` subcases (CS, Lean) — product width and high/low halves, maximum product top bit, least-significant-bit AND, sensitivity and middle-bit influence of every input position, Karatsuba identity and leaf-AND count, schoolbook AND count, n log n versus linear scale, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, no proof on main by path metadata. [evidence](cs/integer-mult-linear-circuits/README.md)

- Entry 548: `monotone-circuit-truly-exponential` subcases (CS, Lean) — upward-closed families under union/intersection, empty/full extremes, principal up-sets and threshold families with minterm deletion, minimal true sets incomparable, AND/OR/restriction/composition preserve monotonicity, square-root versus linear exponent scale, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, disclosed, nothing used), no proof on main by path metadata. [evidence](cs/monotone-circuit-truly-exponential/README.md)

- Entry 549: `e-erdos-girth` subcases (CS, Lean) — triangle-free neighbourhoods independent, C4-free common neighbours at most one, degree-sum counting and average extremes, walk monotonicity/concatenation, distance layers and ball partition, Moore geometric sum, incidence-count scale, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded at variant level (variant proof path on upstream main by path metadata only, no exact-ID proof). [evidence](cs/e-erdos-girth/README.md)

- Entry 550: `e-topp54-solid-grid-tsp` subcases (CS, Lean) — grid adjacency symmetric/irreflexive and colour-flipping, degree at most four, properly two-coloured closed tours even length, tour bounds and spanning-tree doubling scale, rectangle count, Manhattan triangle inequality, ordered-pair/edge counts, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-topp54-solid-grid-tsp/README.md)

- Entry 551: `lehnert-conjecture` subcases (CS, Lean) — word evaluation over concatenation/homomorphisms, injective homomorphisms reflect identity/non-identity so the non-identity word language pulls back along an embedding, Cayley embedding into the permutation group, finite-state product run, dyadic leaf/permutation counts, permutations of finite order, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/lehnert-conjecture/README.md)

- Entry 552: `best-fit-random-order` subcases (CS, Lean) — bin loads sum to total size, volume bound, large items (>1/2) need distinct bins, three items at most 1/3 fit together, complementary pairs, average-load extremes, half-full/two-thirds-full arithmetic shadows, Best Fit choice minimality/existence, permutation invariance of total size and large-item count, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (one open review title claiming a 1.4895 upper bound, title only seen, nothing used), no proof on main by path metadata. [evidence](cs/best-fit-random-order/README.md)

- Entry 553: `g-condorcet-dimension-4-or-5` subcases (CS, Lean) — tournament basics, transitive tournament has a Condorcet winner while the 3-cycle has none, majority over an odd number of strict rankings is a tournament, unanimous/top-ranked winner, squared-distance and zero-coordinate embedding preserving spatial preference (dimension-monotonicity shadow), single-peaked line shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded at variant level (variant proof path on upstream main by path metadata only, no exact-ID proof). [evidence](cs/g-condorcet-dimension-4-or-5/README.md)

- Entry 554: `e-bip-euclid-subq` subcases (CS, Lean) — matching cost nonnegative, an optimal matching exists, nearest-neighbour lower bound, diameter upper bound, partner-swap exchange criterion (uncrossing shadow), translation invariance and scaling of cost, identity optimal when point sets agree, `n !` matchings and `n * k` candidate edges keeping `k` per left point, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-bip-euclid-subq/README.md)

- Entry 555: `g-knyazev-argentati-sine` subcases (CS, Lean) — Rayleigh quotient as a convex combination lies between the eigenvalue extremes, two values in an interval differ by at most the spread, `sin θ ^ 2 ≤ sin θ ≤ θ` on `[0, π/2]` so squared-sine bound ⇒ sine bound ⇒ angle bound, zero angle forces equality, exact two-by-two case difference `2s^2 = spread * s^2`, shift/scale invariance, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: no exact-ID issue, no proof on upstream main by path metadata, crowded externally at path level (external proof-named paths seen, nothing read). [evidence](cs/g-knyazev-argentati-sine/README.md)

- Entry 556: `santa-claus-config-lp-gap` subcases (CS, Lean) — bundle values nonnegative with sum at most the total item size, so a common lower bound `T` forces `m * T ≤ total` and some agent is at most the average, scaling/monotonicity of bundles, eligibility restriction, the same averaging bound for fractional configuration solutions, catalogue window `2 < 13 / 4`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded at variant level (variant proof paths on upstream main by path metadata only), no exact-ID proof path, nothing read. [evidence](cs/santa-claus-config-lp-gap/README.md)

- Entry 557: `e-dyn-mincut` subcases (CS, Lean) — cut values nonnegative, complement-invariant for symmetric weights, singleton cut is the weighted degree, additivity/monotonicity/submodularity, one undirected edge update changes a cut by `δ` exactly when it separates the endpoints, so the global min-cut value moves by at most `|δ|` under one insertion or deletion and is at most every weighted degree, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata, nothing read. [evidence](cs/e-dyn-mincut/README.md)

- Entry 558: `ltf-degree1-weight-bks` subcases (CS, Lean) — character orthogonality over the cube, Bessel `W^{≤1} ≤ 1` for `±1`-valued functions, dictators and dominant-weight threshold functions have `W^{≤1} = 1`, two-variable AND has `W^{≤1} = 3/4`, each weight has the same sign as the corresponding degree-one Fourier coefficient and `theta * avg f ≤ ∑ i, w i * hat f i`, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata, nothing read. [evidence](cs/ltf-degree1-weight-bks/README.md)

- Entry 559: `g-l1-low-rank-constant-factor` subcases (CS, Lean) — entrywise `ℓ₁` distance basics, `ℓ₂` mass at most the square of the `ℓ₁` mass, factorisation-rank basics (zero, monotonicity, addition, scaling, transpose, outer products), unique rank-zero approximant with error `‖A‖₁`, constant-factor error chaining, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata, nothing read. [evidence](cs/g-l1-low-rank-constant-factor/README.md)

- Entry 560: `splay-traversal-conjecture` subcases (CS, Lean) — preorder/inorder permutation and distinct-key traversal, root first, rotations preserving inorder/size/key multiset, per-access depth-cap traversal bound (quadratic from the trivial cap), scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (one open review title claiming the theorem proved in a public Lean library seen, title only, nothing read or used), no proof on main by path metadata. [evidence](cs/splay-traversal-conjecture/README.md)

- Entry 561: `splay-split-conjecture` subcases (CS, Lean) — root-split partition of size/keys, pieces equal to size, one side at least half the non-root keys, rotations preserving inorder/size, height bounds, per-cut depth-cap cost bounds (linear from a constant cap, quadratic from the trivial cap), log-log scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (one open review title claiming the linear split bound proved in a public Lean library seen, title only, nothing read or used), no proof on main by path metadata. [evidence](cs/splay-split-conjecture/README.md)

- Entry 562: `e-3mfd-homeo-np` subcases (CS, Lean) — closed-triangulation f-vector/Euler relations (`F = 2T`, `E = V + T`), tetrahedron face/edge counts, Pachner-move tetrahedron-count changes accumulating to at most `3L` over `L` moves with Euler characteristic preserved, certificate-size and verification-cost polynomial arithmetic, face-pairing encoding counts, NP-shape/equivalence shadows, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-3mfd-homeo-np/README.md)

- Entry 563: `k6-minor-free-hom-distinguishing-closed` subcases (CS, Lean) — homomorphism identity/composition, colourings as homomorphisms into a complete graph, injectivity on cliques (no 6-clique maps into a graph with no 6-clique), K6 branch-set minor shadows, homomorphism-count bounds with equality for an edgeless domain, profile-equality basics, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/k6-minor-free-hom-distinguishing-closed/README.md)

- Entry 564: `g-gasca-maeztu-7` subcases (CS, Lean) — triangular-lattice/monomial count (36 at n = 7), three eight-point sides, lines through two points, one point per coordinate along non-vertical/non-horizontal lines, degree-seven/eight-roots vanishing with interpolation uniqueness, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded at variant level (many variant proof paths on upstream main by path metadata), no exact-ID proof path. [evidence](cs/g-gasca-maeztu-7/README.md)

- Entry 565: `g-conforti-cornuejols` subcases (CS, Lean) — clutter/antichain, hitting-set and blocker-member basics, blocker member inside any hitting set, packing bound ν ≤ τ and weighted form, triangle-edge clutter its own blocker with packing ≤ 1 and transversal ≥ 2, square-cycle equality shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, no proof on main by path metadata. [evidence](cs/g-conforti-cornuejols/README.md)

- Entry 566: `g-triangle-removal-quasipolynomial` subcases (CS, Lean) — deletion sandwich for pairwise edge-disjoint triangles, bipartite triangle-free, at most n choose 3 triangles, Ruzsa–Szemerédi progression-free core with exact count and density identity δ² = (|A|/3)·ε, quasipolynomial scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, no proof on main by path metadata. [evidence](cs/g-triangle-removal-quasipolynomial/README.md)

- Entry 567: `permanent-deterministic-fptas` subcases (CS, Lean) — permanent nonnegativity and zero row, row/column scaling and transpose invariance, diagonal/all-ones/rank-one permanents, permutation-term lower bound, row-sum-product upper bound, multiplicative error chaining, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded, no proof on main by path metadata. [evidence](cs/permanent-deterministic-fptas/README.md)

- Entry 568: `tau-conjecture` subcases (CS, Lean) — integer roots bounded by degree, gate-degree doubling giving the trivial exponential bound, product of distinct linear factors with exactly its prescribed roots, repeated squaring at exponential degree with two integer roots, composition multiplying degrees, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: crowded externally at path/repository level, no exact-ID issue, no proof on upstream main by path metadata. [evidence](cs/tau-conjecture/README.md)

- Entry 569: `rational-matrix-zero-word-polynomial` subcases (CS, Lean) — word products concatenate, zero factor kills the word, determinant of a word, a zero word has a singular factor, invertible factors never multiply to zero, scaling, kernel/range shadow, strictly upper triangular factors die after d factors with the shift matrix sharp at d, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded at variant level, no exact-ID proof path. [evidence](cs/rational-matrix-zero-word-polynomial/README.md)

- Entry 570: `e-pseudosegment-cutting` subcases (CS, Lean) — pieces from cuts, separation forcing two pieces, pair/incidence counts, at most one nearly uncut circle under pairwise separation giving linear lower bound 2n-1 pieces, capacity shadow, quadratic bound from cutting at every intersection point, exponent arithmetic 4/3 < 13/9, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-pseudosegment-cutting/README.md)

- Entry 571: `vass4-pspace` subcases (CS, Lean) — reachability preorder and step-counted composition, monotonicity of runs under shifting counters up (coverability shadow), counter-total bounds with strictly decreasing systems bounded by initial total, weighted invariants, parity shadow, exact boxed-configuration count q(B+1)^4, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/vass4-pspace/README.md)

- Entry 572: `e-planar-euclid-matching` subcases (CS, Lean) — optimal matching exists, nearest-neighbour/diameter bounds, translation invariance and scaling, uncrossing shadow, adjacent pairing cheapest on a line, cheapest of three pairings of four points, stability under perturbation, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (one open review title claiming a partial formalisation, title only seen, nothing used), no proof on main by path metadata. [evidence](cs/e-planar-euclid-matching/README.md)

- Entry 573: `e-disk-graph-clique` subcases (CS, Lean) — common point makes a clique, largest clique exists, pairwise disjoint disks allow only trivial cliques, containment gives adjacency, translation and scaling preserve cliques, colouring and degree bounds, interval Helly shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-disk-graph-clique/README.md)

- Entry 574: `e-frac-matching-local` subcases (CS, Lean) — load and value bounds, saturated vertices form a vertex cover, unsaturated vertices an independent set, maximal fractional matching at least half the value of any fractional matching, uniform `1/Δ` weighting, scaling and integral shadows, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-frac-matching-local/README.md)

- Entry 575: `e-par-maxflow` subcases (CS, Lean) — flow value equals sink inflow, weak duality against every `s`-`t` cut, source-capacity bound, zero flow feasible, flows add and scale, residual capacities nonnegative and pairing to the directed capacities, Brent work-depth shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-par-maxflow/README.md)

- Entry 576: `tree-evaluation-in-l` subcases (CS, Lean) — evaluation equations and value-range preservation, full binary tree counting, size at most exponential in height, Sethi–Ullman register number at most `height + 1`, exactly `h + 1` on complete trees and at most two on combs of unbounded height, configuration counting, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/tree-evaluation-in-l/README.md)

- Entry 577: `vertex-enumeration-polytopes` subcases (CS, Lean) — feasible-set convexity, constraint monotonicity/redundancy, extreme-point midpoint criterion, `2 ^ d` binary vertices of the `d`-cube, simplex vertices, candidate-basis counting, degeneracy/enumeration shadows, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, nothing used), no proof on main by path metadata. [evidence](cs/vertex-enumeration-polytopes/README.md)

- Entry 578: `e-dyn-hull-wc` subcases (CS, Lean) — hull containment/monotonicity/idempotence, interior insertion unchanged, insertion/deletion monotonicity, extreme points among original points, vertex-count bound, segment/midpoint closure, support attainment, two-point hull, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, nothing used), no proof on main by path metadata. [evidence](cs/e-dyn-hull-wc/README.md)

- Entry 579: `e-topp35-freezetag-metric` subcases (CS, Lean) — wake-time relaxation radius/half-diameter lower bounds, sequential `(n-1)*D` shadow, awake-count doubling with `n ≤ 2^k` rounds bound, nearest asleep robot, line scaling, ratio chaining, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, nothing used), no proof on main by path metadata. [evidence](cs/e-topp35-freezetag-metric/README.md)

- Entry 580: `g-submodular-minimization-randomized-lower-bound` subcases (CS, Lean) — diminishing returns, modular/sum/scaling/complement/restriction/translation closure, minimiser existence and local optimality, minimiser lattice, candidate count, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, nothing used), no proof on main by path metadata. [evidence](cs/g-submodular-minimization-randomized-lower-bound/README.md)

- Entry 581: `e-free-set-exponent` subcases (CS, Lean) — hereditary free sets, parabola free sets of any size, at most two points per row/column, two rows at most four, translation/scaling invariance, largest free subset, maximal covering shadow, triple count, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: review-crowded at exact-ID level (review title only seen, nothing used), no proof on main by path metadata. [evidence](cs/e-free-set-exponent/README.md)

- Entry 582: `e-topp22-minlink` subcases (CS, Lean) — link-path concatenation and reversal, obstacle monotonicity, blocked direct segment forces at least two links, clear shortcut, empty-obstacle minimum exactly one, no positive-link path starts or ends inside the obstacle set, segment subdivision, visibility-pair count at most `n ^ 2`, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-topp22-minlink/README.md)

- Entry 583: `g-symmetric-binary-perceptron-algorithmic-threshold` subcases (CS, Lean) — negation symmetry, margin and pattern-deletion monotonicity, single-flip field change, violation energy vanishing exactly on solutions, sign configurations numbering `2 ^ n`, overlap as `n` minus twice disagreements, global energy minimum exists, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/g-symmetric-binary-perceptron-algorithmic-threshold/README.md)

- Entry 584: `indexed-word-problem-virtually-free` subcases (CS, Lean) — word-problem closure under concatenation, inverse-reversal, conjugation and powers, homomorphism pullback, subgroup iff, commutative permutation/commutator shadow, finite-group prefix pigeonhole, word counting, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/indexed-word-problem-virtually-free/README.md)

- Entry 585: `monotone-influence-vs-sensitivity` subcases (CS, Lean) — sensitivity/influence counting, average-sensitivity identity, trivial linear bound, monotone sensitive-coordinate sign, constant/dictator/majority-of-three examples, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: variant-crowded (variant proof path on upstream main by path metadata), no exact-ID proof. [evidence](cs/monotone-influence-vs-sensitivity/README.md)

- Entry 586: `e-topp77-zipper` subcases (CS, Lean) — Hamiltonian-path basics, Euler dual-tree cut-count arithmetic, complete-graph/successor paths, explicit cube/octahedron/tetrahedron Hamiltonian paths, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/e-topp77-zipper/README.md)

- Entry 587: `g-two-sided-simes` subcases (CS, Lean) — count form of Simes rejection, threshold/Bonferroni comparisons, level monotonicity, permutation and sign-flip invariance, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/g-two-sided-simes/README.md)

- Entry 588: `pam-1d-reachability` subcases (CS, Lean) — two-interval piecewise affine evaluation, affine iteration centred at the fixed point, translation reaching-time uniqueness, Lipschitz contraction, slope-product bound, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/pam-1d-reachability/README.md)

- Entry 589: `ef-lower-bound` subcases (CS, Lean) — formula size/evaluation, basic tautologies, modus ponens and toy-Frege soundness, substitution preserving tautologies with quadratic size bound, resolution soundness, pigeonhole shadow, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/ef-lower-bound/README.md)

- Entry 590: `space-needle-power-of-two` subcases (CS, Lean) — odd-part basics, odd part one iff a power of two, shadow step `x + oddPart x` invariant (initial odd part divides every later odd part, so odd part above one never hits a power of two), own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](cs/space-needle-power-of-two/README.md)

- Entry 591: `heisenberg-spin-rings-odd-k-rule` subcases (chemistry, Lean) — magnetisation parity (odd rings never Sz=0), pair-flip sector preservation, bond-diagonal energies, exact dimer singlet/triplet eigenvalues, momentum-index parity, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](chemistry/heisenberg-spin-rings-odd-k-rule/README.md)

- Entry 592: `ionization-energy-exceeds-electron-affinity` subcases (chemistry, Lean) — IE−EA as second difference/strict convexity in electron number, quadratic and screened model gaps with explicit threshold, hydrogenic/screened-model case, charge-transfer positivity, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](chemistry/ionization-energy-exceeds-electron-affinity/README.md)

- Entry 593: `dna-code-gc-rc-6-3-3` subcases (chemistry, Lean) — Hamming metric and reverse-complement isometry/GC preservation, puncturing bound, disjoint radius-one balls, scale arithmetic, own explicit definitions with assumed GC/RC reading disclosed, explicitly non-progress; GitHub all-search exact ID/title: non-duplicate, not crowded by exact search, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-6-3-3/README.md)

- Entry 594: `minimal-lattice-length-six-crossing-knots` subcases (chemistry, Lean) — closed cubic-lattice walk parity, axis step balance, reflection/reversal invariance, segment-pair count, scale arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: upstream exact-ID 0, no proof on main by path metadata, all-GitHub/title issue searches stopped on rate limit so crowding partly unverified. [evidence](chemistry/minimal-lattice-length-six-crossing-knots/README.md)

- Entry 595: `soltes-problem-chemical-graphs` subcases (chemistry, Lean) — transmission/Wiener bounds, deletion defect identity, odd cycle equals deleted path only at length 11, even cycles and complete graphs never, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: upstream exact-ID 0, no proof on main by path metadata, all-GitHub/title issue searches stopped on rate limit so crowding partly unverified. [evidence](chemistry/soltes-problem-chemical-graphs/README.md)

- Entry 596: `clar-covering-polynomial-unimodal` subcases (chemistry, Lean) — Clar-cover counting identity 6|S|+2|M|=|V|, even order, sextet/support bounds, disjointness, log-concavity descent/ascent propagation and catalogue log-concavity failure, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/clar-covering-polynomial-unimodal/README.md)

- Entry 597: `ferromagnetic-spin-ring-singlet-below-triplet` subcases (chemistry, Lean) — magnetisation parity forcing even rings for Sz = 0, ferromagnetic bond-diagonal bounds, exact two-spin singlet 3/4 vs triplet −1/4 eigenvalues, S(S+1) arithmetic, one-magnon gap 1 − cos θ bounds and gap-table arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no exact-ID issue, no proof on main by path metadata. [evidence](chemistry/ferromagnetic-spin-ring-singlet-below-triplet/README.md)

- Entry 598: `parallel-tetrahedra-densest-packing-18-49` subcases (chemistry, Lean) — cube-inscribed regular tetrahedron edges/volume 1/3, difference-body gauge subadditivity/homogeneity and midpoint convexity, separation criteria, density/lattice-density arithmetic with (1/3)/(49/54) = 18/49, catalogue bound-window arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/parallel-tetrahedra-densest-packing-18-49/README.md)

- Entry 599: `saw-one-step-ratio-limit` subcases (chemistry, Lean) — cubic-lattice steps/walks, bipartition parity, displacement and translation invariance, no immediate backtrack, abstract submultiplicative count sequence with ratio-product and min/max bracketing of the two-step square root, one-step/two-step limit relation `L² = μ²`, exact enumerated 3D counts to `n = 13` with ratio bounds, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/saw-one-step-ratio-limit/README.md)

- Entry 600: `yang-maximal-eigenvalue-k-electron-density-matrix` subcases (chemistry, Lean) — abstract nonnegative eigenvalue family with trace bounds, average and counting/Markov bounds, majority-eigenvalue uniqueness, Rayleigh-quotient shadow, Slater unit-eigenvalue trace, Gram Cauchy--Schwarz, partial-trace subset-counting identity, exact open-case trace arithmetic, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no exact-ID issue, no proof on main by path metadata. [evidence](chemistry/yang-maximal-eigenvalue-k-electron-density-matrix/README.md)

- Entry 601: `even-heisenberg-spin-rings-first-excited-triplet` subcases (chemistry, Lean) — magnetisation-sector bounds and exact small sector dimensions, bond-diagonal and diagonal-energy bounds, exact two-spin singlet/triplet eigenvalues, one-magnon dispersion shadow, abstract triplet degeneracy counting, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/even-heisenberg-spin-rings-first-excited-triplet/README.md)

- Entry 602: `regular-octahedra-densest-packing-18-19` subcases (chemistry, Lean) — l1 gauge properties and midpoint convexity, regular vertices/edges, exact volume 4/3 at edge sqrt(2), separation criteria, density and lattice-density arithmetic giving 18/19, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no proof on main by path metadata. [evidence](chemistry/regular-octahedra-densest-packing-18-19/README.md)

- Entry 603: `rock-salt-densest-packing-of-two-sphere-sizes` subcases (chemistry, Lean) — small-radius identities, exact rock-salt density (5/3-sqrt(2))pi and contact distances, CsCl and equal-sphere densities strictly below, ratio antitonicity and rock-salt density maximised at radius ratio sqrt(2)-1, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no proof on main by path metadata. [evidence](chemistry/rock-salt-densest-packing-of-two-sphere-sizes/README.md)

- Entry 604: `ellipsoids-denser-than-0-77074` subcases (chemistry, Lean) — ellipsoid-of-revolution volume and reciprocal-aspect identities, quadratic gauge form and midpoint convexity, density scale/affine invariance, sphere density pi/sqrt(18) below the 0.77074 record threshold by more than 0.03, contact counting, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/ellipsoids-denser-than-0-77074/README.md)

- Entry 605: `hexagonal-and-cubic-ice-same-residual-entropy` subcases (chemistry, Lean) — Pauling estimate (3/2)^N and entropy per oxygen log(3/2), entropy monotonicity/difference/additivity/bounds, local ice-rule arithmetic, handshake bond count, catalogue numeric window, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/hexagonal-and-cubic-ice-same-residual-entropy/README.md)

- Entry 606: `fixed-angle-chain-flat-state-connected` subcases (chemistry, Lean) — planar unit directions and turn angle, acute/non-acute turn cosine signs, flat sign patterns 2^m, displacement bound, two-edge distances, zigzag/arc pairs, lifted dihedral interpolation, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: crowding unverified (search scope stopped on 403 rate limit during dropped candidates). [evidence](chemistry/fixed-angle-chain-flat-state-connected/README.md)

- Entry 607: `benzenoid-sombor-index-internal-vertices` subcases (chemistry, Lean) — Sombor edge weights and counting formulas, affine Sombor formula in hexagons/internal vertices/boundary excess with negative coefficients, conditional monotonicity (boundary excess falling by at most 20 per extra internal vertex), own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: crowding unverified (search scope stopped on 403 rate limit during dropped candidates). [evidence](chemistry/benzenoid-sombor-index-internal-vertices/README.md)

- Entry 608: `fcc-clusters-have-most-contacts-large-n` subcases (chemistry, Lean) — twelve fcc neighbour steps and parity, contacts at most 6n under the assumed degree bound with twice the deficit equal to total missing degree, adding a sphere changes the deficit by exactly 6−k, fcc coefficient 6·2^(1/3) between 7.554 and 7.56, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no proof on main by path metadata. [evidence](chemistry/fcc-clusters-have-most-contacts-large-n/README.md)

- Entry 609: `inverse-power-repulsion-fcc-best-crystal` subcases (chemistry, Lean) — pair energy antitone in distance and scaling, shell bounds with twelve/eight/six-neighbour first-shell contributions, geometric tail bound, cube-root-of-4 window with fcc squared nearest-neighbour distance above 1.12² and bcc below it, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: crowding unverified (403 rate limit stopped that search scope during dropped candidates). [evidence](chemistry/inverse-power-repulsion-fcc-best-crystal/README.md)

- Entry 610: `regular-tetrahedra-denser-than-4000-4671` subcases (chemistry, Lean) — coordinate-model regularity, dihedral angle with 5θ < 2π < 6θ, volume/density shadows with beating-the-record cell threshold 1557/125 for four per cell, parallel 18/49 and honeycomb 1/3 below the record, own explicit definitions, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/regular-tetrahedra-denser-than-4000-4671/README.md)

- Entry 611: `buffered-m-curve-degree-four` subcases (chemistry, Lean) — buffered quartic (all twelve Newton-boundary coefficients positive, own definition) positivity on axes/leading form, interior-negative necessity, no three positive-quadrant points on any ray/vertical/horizontal line, explicit two-well buffered example with diagonal barrier, four-well shadow not buffered, Harnack M(4)=4, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/buffered-m-curve-degree-four/README.md)

- Entry 612: `chemical-m-curve-degree-six` subcases (chemistry, Lean) — buffered sextic (all eighteen Newton-boundary coefficients positive, own definition) positivity on axes/leading form, interior-negative necessity, five-root coefficient relations giving no five distinct positive-quadrant points on any ray/vertical/horizontal line, explicit four-well buffered example, Harnack M(6)=11, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/chemical-m-curve-degree-six/README.md)

- Entry 613: `chem-chaos-no-linear-term` subcases (chemistry, Lean) — homogeneous quadratic field (own definition, no linear terms): equilibrium cone/ray, scaled solutions and periodic orbits never isolated, Euler identity and Jacobian kernel at equilibria, radial cubic scaling, angular field tangent to unit sphere, Euler-top example, scalar finite-time blow-up, chaos-definition audit predicates, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/chem-chaos-no-linear-term/README.md)

- Entry 614: `chem-chaos-six-terms-few-quadratic` subcases (chemistry, Lean) — six-term template (own definition, three linear + three quadratic terms): boundary nonnegativity, invariant axes, energy identity with cubic coefficient b+d+f, unique-equilibrium and energy-decay subcases, constant-divergence volume factor, term-count pigeonhole, chaos-definition audit predicates, explicitly non-progress; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/chem-chaos-six-terms-few-quadratic/README.md)

- Entry 615: `two-separate-limit-cycles-seven-reactions` subcases (chemistry, Lean) — seven-reaction two-species mass-action template (own definition): boundary/conservation shadows, Brusselator equilibrium and Hopf trace/determinant, Dulac-multiplier identity, return-map displacement at-most-one-cycle shadow, Liénard energy identity, Harnack/monomial-slot arithmetic, chaos-definition audit predicates, explicitly non-progress; File entry, checker not ready, desk `not_available`; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/two-separate-limit-cycles-seven-reactions/README.md)

- Entry 616: `one-cell-foam-body-centred-cubic-optimal` subcases (chemistry, Lean) — Kelvin one-cell foam (own definitions): normalised-area comparisons (flat truncated octahedron beats rhombic dodecahedron/cube/hexagonal prism, sphere bound below), bcc parity/nearest-neighbour/covolume, infimum shadows, explicitly non-progress; desk dealt lease, notes ok=None unverified, lease released ok=True; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/one-cell-foam-body-centred-cubic-optimal/README.md)

- Entry 617: `lennard-jones-plane-ground-state-triangular` subcases (chemistry, Lean) — Lennard--Jones plane ground state (own definitions): pair minimum/sign, lattice-sum scale optimisation, shell/coordination bounds, triangular neighbours/density, search-value ordering, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded. [evidence](chemistry/lennard-jones-plane-ground-state-triangular/README.md)

- Entry 618: `fixed-angle-ring-nonacute-flat-connected` subcases (chemistry, Lean) — non-acute fixed-angle ring flat shapes (own definitions): turn/dot bounds, two-edge distance, sign patterns, winding constraint, regular-polygon turns, closure/continuity shadows, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: variant-crowded at reduction level, no proof on main by path metadata. [evidence](chemistry/fixed-angle-ring-nonacute-flat-connected/README.md)

- Entry 619: `dirichlet-stereohedron-more-than-38-facets` subcases (chemistry, Lean) — Voronoi stereohedron facet count (own definitions): half-space/bisector basics, separation shadow, Euler/simple/simplicial counting (39 faces not simplicial), explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dirichlet-stereohedron-more-than-38-facets/README.md)

- Entry 620: `molecular-graph-global-rigidity-conjecture` subcases (chemistry, Lean) — molecular global rigidity (own definitions): law of cosines (bond lengths + angle determine neighbour distance), reflection mirror ambiguity, regular tetrahedron, path/cycle/carbon counting shadows, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/molecular-graph-global-rigidity-conjecture/README.md)

- Entry 621: `irrational-lattices-same-powder-peak-positions` subcases (chemistry, Lean) — powder peak spectra (own definitions): Gram recovery from basis peaks, shear reparametrisation, rational/common-factor peak shadows, irrational rectangular √2 lattice with integral peak ratios, square/hexagonal peaks, reduced-form minimum, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: review-crowded at review level, no proof on main by path metadata. [evidence](chemistry/irrational-lattices-same-powder-peak-positions/README.md)

- Entry 622: `rna-design-stacking-np-hard` subcases (chemistry, Lean) — RNA design stacking shadow (own definitions): complement involution, WC/wobble pair counts 4/6, sequence/structure search-space bounds, stacking-energy bounds/additivity/reversal, compatible-sequence count, certificate/DP shadows, unique-MFE and integer-gap shadows, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/rna-design-stacking-np-hard/README.md)

- Entry 623: `saw-3d-polynomially-subballistic` subcases (chemistry, Lean) — 3D self-avoiding walk displacement shadow (own definitions): unit-step basics, displacement additivity, trivial ballistic bound squared displacement at most n^2, parity and no odd return, straight walk attains n^2, abstract subballistic ratio bound, Markov/mean-square/count shadows, enumeration windows, explicitly non-progress; desk outage, no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/saw-3d-polynomially-subballistic/README.md)

- Entry 624: `peierls-hubbard-antiaromatic-rings-bond-alternation` subcases (chemistry, Lean) — Hubbard ring alternating-bond shadow (own definitions): alternating pattern period two, elastic energy values/decomposition, diagonal factor +-1/4, per-bond and total-energy lower-bound shadows, elastic symmetrisation identity and conditional criterion, Fock/sector dimensions, explicitly non-progress; explicit desk lease, notes ok=None unverified, lease released ok=True; GitHub all-search exact ID/title metadata only: crowding unverified (403 rate limit stopped search scope during a dropped candidate). [evidence](chemistry/peierls-hubbard-antiaromatic-rings-bond-alternation/README.md)

- Entry 625: `lieb-thirring-semiclassical-gamma-one-three-dimensions` subcases (chemistry, Lean) — Lieb-Thirring gamma=1 shadow (own definitions): semiclassical constant cube/bounds, Fermi-gas equality, Weyl density, scaling, t^(5/3) convexity/superadditivity, Young/Legendre shadow, eigenvalue negative-part bounds, explicitly non-progress; desk outage no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/lieb-thirring-semiclassical-gamma-one-three-dimensions/README.md)

- Entry 626: `lieb-simon-monotonicity-electronic-energy` subcases (chemistry, Lean) — Lieb–Simon monotonicity shadow (own definitions): total/electronic split, dilation trial bound and virial case, charge-affine concavity, double-delta energy proved strictly rising under stretching, united/separated arithmetic, explicitly non-progress; desk outage no lease/notes; GitHub all-search exact ID/title metadata only: crowding partly unverified (403 rate limit stopped search scope). [evidence](chemistry/lieb-simon-monotonicity-electronic-energy/README.md)

- Entry 627: `hohenberg-kohn-theorem-lieb-potential-class` subcases (chemistry, Lean) — Hohenberg–Kohn shadow (own definitions): variational monotonicity, shared-density strictness contradiction, one-electron reconstruction and uniqueness up to a constant, pairing determination, explicitly non-progress; desk outage no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/hohenberg-kohn-theorem-lieb-potential-class/README.md)

- Entry 628: `heisenberg-odd-ring-first-excited-state` subcases (chemistry, Lean) — odd-ring shadow (own definitions): Sz parity/no zero sector, sector dimensions, frustration counting, triangle/two-spin levels, multiplet degeneracy, explicitly non-progress; desk outage no lease/notes; GitHub all-search exact ID/title metadata only: crowding partly unverified (upstream exact-ID 0, 403 rate limit stopped scope). [evidence](chemistry/heisenberg-odd-ring-first-excited-state/README.md)

- Entry 629: `dna-tiles-truncated-octahedron-bond-types` subcases (chemistry, Lean) — truncated-octahedron counting shadow (own definitions): Euler/handshake/face sides, pigeonhole reuse of 14 types over 36 edges, proper-colouring/matching bounds, tile triples, explicitly non-progress; desk steps_paused no lease/notes; GitHub all-search exact ID/title metadata only: crowding partly unverified (upstream exact-ID 0 exact, 403 rate limit stopped scope). [evidence](chemistry/dna-tiles-truncated-octahedron-bond-types/README.md)

- Entry 630: `finite-second-moment-wannier-basis-chern-trivial` subcases (chemistry, Lean) — Wannier spread/Chern shadow (own definitions): second-moment/Chebyshev/translation/scaling, metric-dominates-curvature Chern spread lower bound, Wilson/Zak quantisation, exponential moment bound, QWZ gap closings, explicitly non-progress; desk steps_paused no lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/finite-second-moment-wannier-basis-chern-trivial/README.md)

- Entry 631: `dissipation-coherence-eleven-states` subcases (chemistry, Lean) — coherence/ring shadow (own definitions): conditional uncertainty cap, homogeneous-ring coherence below state count and half affinity, eleven-state cap and threshold, monotonicity/scaling, affinity additivity, explicitly non-progress; File/checker-not-ready, desk steps_paused no lease/notes; GitHub all-search exact ID/title metadata only: upstream exact-ID 0 then 403 rate limit stopped scope, crowding partly unverified. [evidence](chemistry/dissipation-coherence-eleven-states/README.md)

- Entry 632: `conduction-class-cix-nonsingular` subcases (chemistry, Lean) — inverse-pattern shadow (own definitions): bipartite signing forces same-sign/diagonal inverse entries to vanish so mixed diagonal impossible there, neighbour conducts back, triangle/path explicit inverses, explicitly non-progress; File/checker-not-ready, desk batch a done/dropped released ok=True, batch b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/conduction-class-cix-nonsingular/README.md)

- Entry 633: `dna-code-gc-rc-7-3-3` subcases (chemistry, Lean) — length-7 GC/RC shadow (own definitions, assumed GC=3/RC reading disclosed): self-RC distance always odd so at least 3 iff not 1, no fixed word, puncturing bound 4096, disjoint radius-one balls, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-7-3-3/README.md)

- Entry 634: `infinite-steady-states-degree-three` subcases (chemistry, Lean) — weakly reversible termolecular shadow (own definitions, posed constraints untouched, File/checker-not-ready): positive steady states exactly the line k₂y=k₁x, unique in each stoichiometric class, Jacobian determinant zero with negative trace on the line, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/infinite-steady-states-degree-three/README.md)

- Entry 635: `dna-code-gc-rc-7-4-3` subcases (chemistry, Lean) — length-7 GC/RC code shadow (own definitions, assumed GC content 3 / distance at least 4, posed target untouched, File/checker-not-ready): self-RC distance odd so at least 4 iff at least 5, puncturing bound 1024, disjoint radius-one balls, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-7-4-3/README.md)

- Entry 636: `dna-code-gc-rc-8-4-4` subcases (chemistry, Lean) — length-8 GC/RC code shadow (own definitions, assumed GC content 4 / distance at least 4, posed target untouched, File/checker-not-ready): self-RC distance even so at least 4 iff not 0 or 2, RC-fixed words exist and are excluded, puncturing bound 1024, disjoint radius-one balls, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-8-4-4/README.md)

- Entry 637: `transmission-irregular-fullerene` subcases (chemistry, Lean) — transmission shadow (own definitions, posed target untouched, File/checker-not-ready): all-distinct transmissions force spread at least n-1, adjacent transmissions differ by at most n-2, twelve pentagons from Euler arithmetic, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/transmission-irregular-fullerene/README.md)

- Entry 638: `fullerene-maximum-wiener-index-nanotubes` subcases (chemistry, Lean) — Wiener/transmission shadow (own definitions, posed target untouched, File/checker-not-ready): ordered Wiener bounds, twelve pentagons from Euler arithmetic, (5,5)-nanotube parity Wiener formulas from search, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/fullerene-maximum-wiener-index-nanotubes/README.md)

- Entry 639: `median-eigenvalues-degree-four-sqrt-two` subcases (chemistry, Lean) — median-eigenvalue shadow (own definitions, posed target untouched, File/checker-not-ready): upper-median count/moment bounds (only median^2 ≤ 8 at scale, weaker than √2), bipartite median signs, explicit small spectra, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/median-eigenvalues-degree-four-sqrt-two/README.md)

- Entry 640: `dna-code-gc-rc-10-6-5` subcases (chemistry, Lean) — length-10 GC/RC code shadow (own definitions, assumed GC content 5 / distance at least 6, posed target untouched, File/checker-not-ready): self-RC distance even so at least 6 iff not 0, 2 or 4, code and RC image disjoint so union doubles size, puncturing bound 1024, disjoint radius-two balls, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-10-6-5/README.md)

- Entry 641: `dna-code-gc-rc-10-5-5` subcases (chemistry, Lean) — length-10 GC/RC code shadow (own definitions, assumed GC content 5 / distance at least 5, posed target untouched, File/checker-not-ready): self-RC distance even so at least 5 iff not 0, 2 or 4, cross-RC distance symmetric, code and RC image disjoint so union doubles size, puncturing bound 4096, disjoint radius-two balls, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dna-code-gc-rc-10-5-5/README.md)

- Entry 642: `benzenoid-convexity-deficit-unimodal` subcases (chemistry, Lean) — fixed-polyhex deficit shadow (own definitions, posed deficit notion unpinned, posed target untouched, File/checker-not-ready): perimeter-deficit and directional-gap distributions unimodal in enumeration to h = 11, mode maximality, log-concave fall persistence, perimeter parity/bounds, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/benzenoid-convexity-deficit-unimodal/README.md)

- Entry 643: `alternating-hexagons-maximum-resonant-subset-canonical` subcases (chemistry, Lean) — alternating-hexagon/Clar shadow (own definitions, posed maximal/canonical notions unpinned, posed target untouched, File/checker-not-ready): per-matching reading fails in shadow with holes at h = 6 and hole-free at coronene, global Clar-maximum remainder unique for hole-free h ≤ 8 enumerated, alternating-pattern/sextet-counting/Clar-bound/maximality basics, explicitly non-progress; desk batches a/b steps_paused no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/alternating-hexagons-maximum-resonant-subset-canonical/README.md)

- Entry 644: `nut-fullerene-odd-frustration-only-c42` subcases (chemistry, Lean) — nut/frustration shadow (own definitions, posed notions unpinned, posed target untouched, File/checker-not-ready): exactly one sampled nut C42 with frustration index 7 (odd) and one sampled nut C44 with frustration 6 (even), no other sampled fullerene nut, kernel-sign/signing-obstruction/frustration-parity/pentagon-bound basics, explicitly non-progress; desk dealt dropped/done problems (scout leases released ok=True), explicit lease not_available, no working lease/notes; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/nut-fullerene-odd-frustration-only-c42/README.md)

- Entry 645: `dissipation-coherence-uniform-fewer-32-states` subcases (chemistry, Lean) — uniform-ring dissipation–coherence shadow (own definitions, posed uniform/bound notions unpinned, posed target untouched, File/checker-not-ready): coherence below state count and below half affinity, beating 30 with 31 states needs rate ratio below 1/61, inhomogeneous shadow can exceed half affinity so definition matters, explicitly non-progress; desk dealt done/dropped problems (scout leases released ok=True), explicit lease not_available, no working lease/notes, two candidates dropped on GitHub titles only; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/dissipation-coherence-uniform-fewer-32-states/README.md)

- Entry 646: `shorter-lattice-knot-up-to-eight-crossings` subcases (chemistry, Lean) — lattice-knot shadow (own definitions, record table/conventions unpinned, posed target untouched, File/checker-not-ready): closed lattice walks have even length, axis/extent bounds, explicit 26-step polygon verified simple with unit steps (determinant 3 outside Lean, knot type not proved), SAP enumeration to length 18, explicitly non-progress; desk `steps_paused`, no working lease/notes, first candidate dropped after a sibling GitHub issue body was returned and not used; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/shorter-lattice-knot-up-to-eight-crossings/README.md)

- Entry 647: `ball-packing-average-coordination-above-12-6129` subcases (chemistry, Lean) — average-coordination shadow (own definitions, posed definition unpinned, posed target untouched, File/checker-not-ready): degree cap 12, beating 12.6129 forces a 13-contact sphere, FCC+octahedral and checkerboard families average exactly 12 (degrees 18/6), hole-radius ratios, explicitly non-progress; desk `steps_paused`, no working lease/notes, two candidates dropped on GitHub metadata (exact proof path; review title claiming settled); GitHub all-search exact ID/title metadata only: crowding partly unverified after a 403 rate limit stopped that scope, no proof on main by path metadata. [evidence](chemistry/ball-packing-average-coordination-above-12-6129/README.md)

- Entry 648: `cubic-eight-circulant-nut-graph` subcases (chemistry, Lean) — eight-orbit cubic nut shadow (own definitions, posed symmetry convention unpinned, posed target untouched, File/checker-not-ready): orbit counting 8m vertices/12m edges, symmetry eigenvalue ±1 (1 for odd order), orbit-constant/alternating kernel descent to eight-vertex quotient, neighbours of both signs, sign-count exclusions, circulant |cos|=1/2 condition, explicitly non-progress; desk `steps_paused`, no working lease/notes, catalogue otherwise exhausted apart from done/crowded/File entries and this problem revisited after its iteration-12 search was 403 rate-limited; GitHub all-search exact ID/title metadata only: non-duplicate, not crowded, no proof on main by path metadata. [evidence](chemistry/cubic-eight-circulant-nut-graph/README.md)

- Entry 649: `oeis-a281977.R2.H2` subcases (math, Lean) — `4u^4+Y^2+Z^2+W^2=2m` with square condition for odd `m<4000` by 2000-entry witness table, criterion `m=Y^2+2t^4`, necessary bounds, explicitly non-progress; desk `steps_paused`, no working lease/notes; GitHub all-search exact ID/title metadata only: exact non-duplicate, variant crowded (open sibling PRs), no proof on main by path metadata. [evidence](math/oeis-a281977.R2.H2/README.md)

- Entry 650: `PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.H2` subcases (math, Lean) — sum of four tetrahedral numbers for `344017 < N ≤ 346017` by 2000-entry witness table, cube reformulation, equal-summand family, necessary bounds, explicitly non-progress; desk `steps_paused`, no working lease/notes; GitHub all-search exact ID/title metadata only: exact non-duplicate, variant crowded (open sibling PRs, child proof path on main). [evidence](math/PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H2.R1.H2/README.md)

- Entry 651: `oeis-a286885.R1.H2.R1.H2` subcases (math, Lean) — `x^2+3y^2+54z^2=6n+1` for `2000 < n ≤ 4000` by 2000-entry witness table, `z=0` criterion, square family, necessary bounds, explicitly non-progress; desk `steps_paused`, no working lease/notes; GitHub all-search exact ID/title metadata only: exact non-duplicate, variant crowded (closed child/sibling PRs, child proof paths on main). [evidence](math/oeis-a286885.R1.H2.R1.H2/README.md)

- Entry 652: `oeis-a395056.R1.H1.R1.H2` subcases (math, Lean) — distinct primes `q+r=2p` for `2000 < p ≤ 4000` by 2000-entry witness table, prime-`q` criterion, necessary bounds, explicitly non-progress; scout batch a released ok=True, then desk `steps_paused` twice, no working lease/notes; GitHub all-search exact ID/title metadata only: exact non-duplicate, variant crowded (closed child/sibling PRs, child proof paths on main). [evidence](math/oeis-a395056.R1.H1.R1.H2/README.md)

- Entry 653: `OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H2.R1.H1` FULL proof (math, Lean) — stated step H1 proved as written: totient equation `φ(k²+1)=k·φ(k+1)` never holds for odd `k` in 301–600 (300 factorization-certified totient lemmas), so hypotheses contradictory; scout batch a cap 8, other 7 leases released ok=True, working lease released ok=True; GitHub all-search exact ID/title metadata only: exact non-duplicate, variant crowded (open ancestor/sibling PRs, ancestor/sibling paths on main). [evidence](math/OeisA67720.prime_add_one_of_a.R2.H3.R1.H3.R1.H2.R1.H1/README.md)

- Entry 654: `OeisA238568.conjecture_3.R2.H2` subcases (math, Lean, explicitly non-progress) — prime `n²+j-1` with `1≤j<π(n²)` for `100<n≤2100` by 2000 norm_num-certified witnesses (max `j=109`, `110≤π(n²)` from first 110 primes), plus criterion and necessary witness conditions; full H2 needs prime-gap bound of size `π(n²)`, beyond Bertrand/Nagura/Mathlib; scout batch a cap 8, other 7 leases released ok=True, working lease released ok=True; GitHub all-search exact ID/title metadata only: exact non-duplicate (open child batch #367645 prefix only), variant crowded (54 titles/17 open, 45 code paths). [evidence](math/OeisA238568.conjecture_3.R2.H2/README.md)

- Entry 655: `oeis-a230252.R1.H2` subcases (math, Lean, explicitly non-progress) — positive `x+y=n` with `2x+1`, `x²+x+1`, `y²+y+1` prime for `890<n≤2890` by 2000-entry witness table, eight chunks of 250, `norm_num`-certified primality (max `x=755`, max prime `8326111`), plus criterion and necessary conditions (`x,y<n`; each `1` or not `1 mod 3`); full H2 needs prime values of `y²+y+1` (fixed admissible `x` sets cover only 18689/19110 of `891..20000`); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact non-duplicate (open child PR #267718), variant crowded (12 titles/1 open, sibling/reduction/child code paths). [evidence](math/oeis-a230252.R1.H2/README.md)

- Entry 656: `oeis-a249902.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `1000<k≤2012`, `k%30=12` by 34 factor certificates (two chunks of 17; prime factor `q≤147779` of `2·3^k−1` or `2·3^k+1`, `q` prime by `norm_num`, divisibility by kernel `decide` with raised limits disclosed, no `native_decide`), plus factor-obstruction criterion and necessary divisor condition on `k+1`; full H2 untouched (no `k≤10002` satisfies all hypotheses: small-factor/`k+1`-factor check, Miller-Rabin on six survivors); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact non-duplicate (no standalone exact title/proof path, open variant PR #333430), variant crowded (24 titles/1 open, 24 code paths). [evidence](math/oeis-a249902.R1.H2/README.md)

- Entry 657: `Erdos680.erdos_680.parts.i.R1.H2.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `28000<n≤30000` under the stated hypotheses, eight chunks of 250 by `interval_cases` (1866 congruence failures, 78 prime `n+4`/`n+6`/`n+8` by `norm_num`, 56 qualifying cases with prime witness `n+k`, `k≤34`, `norm_num` primality, `minFac` via `Nat.Prime.minFac_eq`), plus prime-witness criterion and necessary conditions; full step untouched (qualifying `n≤1000000` all have prime witness `k≤114` by sieve, general case needs prime gaps of order `√n`); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact non-duplicate (0 exact titles, no exact proof path), variant crowded (7 titles/3 open incl. parent PR #190500). [evidence](math/Erdos680.erdos_680.parts.i.R1.H2.R1.H2/README.md)

- Entry 658: `mo-331984.R3.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `32773<u≤34773` under the stated hypotheses, eight chunks of 250 by `interval_cases` (1000 even, 201 prime+2 by `norm_num`, 799 prime-pair witnesses `x=p*q`, `p+q=u+1`, totient via `Nat.totient_mul`/`Nat.totient_prime`), plus prime-pair criterion and necessary conditions; full step untouched (allowed odd `u<200000` all have a prime pair by sieve, general case Goldbach-strength); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact crowded (open PR #292458 title mentions reducing this step, title only seen), variant crowded (22 titles/4 open). [evidence](math/mo-331984.R3.H2/README.md)

- Entry 659: `OeisA105020.conjecture.R1.H2.R1.H3` subcases (math, Lean, explicitly non-progress) — conclusion for `k<2000` under the stated hypotheses (`6k+5`, `12k+7`, `12k+5` non-prime), eight chunks of 250 by `interval_cases` (725/457/255 hypothesis contradictions, 563 prime-pair witnesses `a<b`, `a+b+2=2k`, primes `6a+11`/`6b+11` by `norm_num`), plus partition criterion and necessary conditions; full step untouched (qualifying `k≤20000` all have a pair by sieve, general case Goldbach partition of `12k+10` into primes `5 mod 6`); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact-ID title only closed child PR #351468, variant crowded (23 titles/3 open). [evidence](math/OeisA105020.conjecture.R1.H2.R1.H3/README.md)

- Entry 660: `oeis-a124867.R1.H2.R1.H2.R2.H1` subcases (math, Lean, explicitly non-progress) — conclusion for `583≤m<2583` under `m` non-prime, eight chunks of 250 by `interval_cases` (270 prime-`m` contradictions, 1730 prime-pair witnesses `p+q=2m` by `norm_num`, max `q=2687`), plus partition criterion and necessary conditions (neither prime 2, both odd, midpoint between); full step untouched (composite `m≤100000` all have a pair by sieve, general case Goldbach); desk dealt six then `steps_paused` twice, working lease kept and all leases released verified; GitHub all-search exact ID/title metadata only: exact 0 matches, variant crowded (23 titles/1 open sibling). [evidence](math/oeis-a124867.R1.H2.R1.H2.R2.H1/README.md)

- Entry 661: `oeis-a090688.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `400<k<2401` under non-square hypothesis, eight chunks of 250 by `interval_cases` (28 square-`k` contradictions, 1972 prime witnesses `k*x^2-1` by `norm_num`, max prime 35562383), plus witness criterion and necessary conditions (prime value forces `k` non-square, `x^2` divides prime plus one); full step untouched (non-square `k≤100000` all but two have witness `x≤500` by trial division, general case Bunyakovsky-type); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact 6 child titles/no exact title, variant crowded (12 titles/0 open). [evidence](math/oeis-a090688.R1.H2/README.md)

- Entry 662: `mo-432432.R2.H1` subcases (math, Lean, explicitly non-progress) — conclusion for `24<z<2025`, eight chunks of 250 by `interval_cases`, each refuted by a prime divisor `p` of `z^3+1` with `p^2` not dividing it by `norm_num` (largest `p=3413257`), plus refutation criterion and necessary conditions (not squarefree, factorisation); full step untouched (powerful `z^3+1` for `0≤z≤50000` only at `z=0,2,23` by factoring, general case Siegel/abc-type); desk `steps_paused` twice, stored metadata, no leases; GitHub all-search exact ID/title metadata only: exact 12 child/batch titles/no exact title, variant crowded (18 titles/2 open). [evidence](math/mo-432432.R2.H1/README.md)

- Entry 663: `oeis-a361914.R1.H1` subcases (math, Lean, explicitly non-progress) — conclusion for `b<202`, four chunks of 50 by `interval_cases` (composite `1+b+b^2` by factor certificate; prime values via `c^4≤p`, `2^(l-1)≤p`, `l∣p-1` order of `c` mod `p`, remaining `(c,l)` by `norm_num`; `b=5,90` give `p=31,8191`), plus factor criterion, necessary conditions and congruence families `b%7∈{2,4}`, `b%13∈{3,9}`, `b%19∈{7,11}`; full step untouched (only two known solutions for `b≤10^6`/`c≤200000` outside Lean, general case Nagell–Ljunggren-type); desk dealt five then `steps_paused` twice, leases released verified; GitHub all-search exact ID/title metadata only: exact 4 child titles (2 open)/no exact title, variant crowded (7 titles/2 open). [evidence](math/oeis-a361914.R1.H1/README.md)

- Entry 664: `oeis-a163511.R1.H4.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for every `m` when `p∈{13,17,31,61,89,107,127,521,607,1279}` (Mersenne-prime exponents, `2^p-1` prime by Lucas–Lehmer `norm_num` extension, so the gcd hypotheses are contradictory), three chunks, plus criterion, necessary conditions (`1<m`, prime `q∣m`, `q∣2^p-1`, `q∣3^p-1`) and reachability bound; full step untouched (no pair satisfies all hypotheses for allowed `p<200`, odd `m<10000` outside Lean); desk dealt three then `steps_paused` twice, leases released verified, extractor exposure on a rejected candidate disclosed; GitHub all-search exact ID/title metadata only: exact 2 child titles (closed)/no exact title, variant crowded (17 titles/3 open). [evidence](math/oeis-a163511.R1.H4.R1.H2/README.md)

- Entry 665: `oeis-a230194.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `1005<n<3006`, eight chunks of 250 explicit witness triples with eleven prime values certified by `norm_num`, plus witness criterion and necessary conditions (`x,y,z≥2`, hence `n≥6`); full step untouched (decompositions for all `n≤20005` outside Lean, general case Dickson-type prime constellations); desk `steps_paused` twice, no lease/notes, stored metadata; GitHub all-search exact ID/title metadata only: exact 5 child/batch titles (1 open child)/no exact title, variant crowded (11 titles/2 open), one descriptive child/batch title seen after writing, not used. [evidence](math/oeis-a230194.R1.H2/README.md)

- Entry 666: `Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for all `q j` satisfying the hypotheses whenever `J≤22359`, by size: closed form `v 4 J=(2J²+4J+1)(2J²+8J+7)≤10^18` exactly up to `J=22359` (sharp), plus criterion and necessary condition `J≥22360` for any equality; full step untouched (17868 pairs with `v q j>10^18` checked outside Lean, no equality; general case exponential-versus-quartic Diophantine); desk batch a cap 8, kept on dealt lease, all leases released verified; GitHub all-search exact ID/title metadata only: exact 1 closed child title/no exact title, variant crowded (127 titles for `1601.03081`, 11 open among 100 returned), one descriptive variant title seen after writing, not used. [evidence](math/Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.H2/README.md)

- Entry 667: `oeis-a053728.R1.H1` subcases (math, Lean, explicitly non-progress) — conclusion for `8≤m<2008` (eight chunks of 250, 1000 explicit prime-pair witnesses by `norm_num`), plus criterion and necessary conditions; full step untouched (prime pairs for all even `m≤200000` outside Lean; general case Goldbach-strength); desk `steps_paused`, stored scout metadata, no lease/notes; GitHub all-search exact ID/title metadata only: exact 14 child/batch titles (2 open batch)/no exact title, variant crowded (16 titles, 2 open). [evidence](math/oeis-a053728.R1.H1/README.md)

- Entry 668: `oeis-a237819.R1.H2.R1.H2` subcases (math, Lean, explicitly non-progress) — conclusion for `5000<n<7001` (eight chunks of 250, explicit prime witnesses by `norm_num`, `sqrt(n-p)=53` in 1989 cases, 83 in 11), plus criterion and necessary conditions; full step untouched (witnesses for all `5000<n≤100000` outside Lean; general case needs Sophie-Germain-type primes/prime-gap control); desk `steps_paused`, stored scout metadata, no lease/notes; GitHub all-search exact ID/title metadata only: exact 16 child/batch/sibling titles (2 open child)/no exact title, variant crowded (38 titles, 6 open). [evidence](math/oeis-a237819.R1.H2.R1.H2/README.md)

## Build and verify


```bash
lake exe cache get
lake build
```

Lean toolchain: `leanprover/lean4:v4.33.1` (see `lean-toolchain`).
The proofs contain no `sorry` and no `native_decide`. They were
kernel-checked on 7–10 December 2026 with Lean 4.33.1; `#print axioms`
reports only `propext` and `Quot.sound` for
`Musemath.Mo444956.main`, and `propext`, `Classical.choice` and
`Quot.sound` for `Musemath.Mo145263.main`,
`Musemath.WpTammes.main`, `Musemath.OeisA373613.main` and
`Musemath.Mse4782732.main` and
`Musemath.Mse698138.main`, `Musemath.Erdos697.main`,
`Musemath.OeisA152484.main`,
`Musemath.OeisA225053.main`,
`Musemath.OeisA225053.main_h2` and
`Musemath.Mo221066.main`,
`Musemath.Mo382508.main`,
`Musemath.OeisA234808.main`,
`Musemath.OeisA077391.main`,
`Musemath.OeisA262526.main`,
`Musemath.OeisA066722.main`,
`Musemath.OeisA236102.main`,
`Musemath.OeisA133411.main`,
`Musemath.OeisA330995.main`,
`Musemath.OeisA238646.main`,
`Musemath.OeisA199331.main`,
`Musemath.OeisA084746.main`,
`Musemath.OeisA102237.main`,
`Musemath.OeisA096659.main`,
`Musemath.OeisA083414.main`,
`Musemath.OeisA099501.main`,
`Musemath.OeisA081978.main`,
`Musemath.OeisA077402.main`,
`Musemath.OeisA068704.main`,
`Musemath.OeisA103783.main`,
`Musemath.OeisA120299.main`,
`Musemath.OeisA122537.main`,
`Musemath.OeisA353075.main`,
`Musemath.OeisA100949.main`,
`Musemath.OeisA236192.main`,
`Musemath.OeisA063897.main`,
`Musemath.OeisA069804.main`,
`Musemath.OeisA265652.main`,
`Musemath.OeisA151750.main`,
`Musemath.OeisA343974.main`,
`Musemath.OeisA110673.main`,
`Musemath.OeisA099468.main`,
`Musemath.OeisA229610.main`,
`Musemath.OeisA355885.main`,
`Musemath.OeisA144743.main`,
`Musemath.OeisA187808.main`,
`Musemath.OeisA014092.main`,
`Musemath.OeisA294652.main`,
`Musemath.OeisA282318.main`,
`Musemath.OeisA077767.main`,
`Musemath.OeisA088018.main`,
`Musemath.OeisA303702.main`,
`Musemath.OeisA095017.main`,
`Musemath.OeisA250204.main`,
`Musemath.OeisA260928.main`,
`Musemath.OeisA220419.main`,
`Musemath.OeisA120123.main` and
`Musemath.OeisA120121.main` and
`Musemath.OeisA051250.main` and
`Musemath.OeisA248189.main` and
`Musemath.OeisA052999.main` and
`Musemath.OeisA249112.main` and
`Musemath.OeisA240130.main` and
`Musemath.OeisA188542.main` and
`Musemath.OeisA319012.main` and
`Musemath.OeisA122707.main` and
`Musemath.OeisA187757.main`,
`Musemath.OeisA242170.main`,
`Musemath.OeisA248036.main`,
`Musemath.OeisA372078.main` and
`Musemath.OeisA056636.main` and
`Musemath.OeisA127441.main` and
`Musemath.OeisA186255.main` and
`Musemath.OeisA373634.main` and
`Musemath.OeisA053194.main` and
`Musemath.OeisA058887.main` and
`Musemath.OeisA247097.main` and
`Musemath.OeisA128913.main`, only `propext` and
`Quot.sound` for `Musemath.OeisA045999.main` and
`Musemath.OeisA214495.main`,
`Musemath.OeisA343950.main` and
`Musemath.OeisA258141.main`, and
only `propext` for `Musemath.OeisA338686.main`.

## Status and credit

Worked on 2026-12-07–11 for @Allknowingroger, with Muse as the agent
tool, under the Apache License 2.0. No fork or upstream pull
request has been opened from this repository; any upstream
submission is a separate decision for the repository owner.
