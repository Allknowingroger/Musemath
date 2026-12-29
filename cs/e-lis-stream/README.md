# e-lis-stream — subcases (entry 448, non-progress)

Stated problem (CS, Lean-check): is there a randomized one-pass
streaming algorithm using polylog(n) bits that, on every length-n
sequence over {1..n}, outputs with probability ≥ 2/3 a value
between L/2 and L, where L is the length of the longest increasing
subsequence?  Deterministic constant-factor approximation needs
Θ̃(√n) space; randomized lower bounds are only Ω(log² n)-type.  An
answer is a polylog-space randomized algorithm or an n^{Ω(1)}
randomized space lower bound.  The Lean file uses its own explicit
definitions and is not claimed as a proof of the posed target; the
randomized question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the usage
reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT): scout 8
sequential desk batches a–h (networks, data, security, parallel,
streaming, online, robotics, vision; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs53.log); 13 scout releases ok=True.  Batches a/c stopped
after two nothing_matches errors, e–h after two unparseable
JSONDecodeError responses each (8 such deals, no lease identifier
saved for those, counted against headroom and disclosed; a first
explicit-lease attempt on a stored-catalogue candidate and one
retry likewise returned unparseable responses with no lease
identifier saved, disclosed).  Structural candidates (smallest
grammar, LZ77 pattern matching, edit distance, CCV/DFS/perfect
matching in NC, LOCAL colouring, one-vs-two cycles, CONGEST SSSP)
were analysed and released with no claim; dead ends incl.
conjunctive-complement-closure avoided as chosen target.
e-lis-stream, dealt in batch b and released, was then leased
explicitly.  othersWorking 0 throughout, crowding unverified.

Search (side probes, not formalised except the subcases below;
`lis53_search.py`, `lis53_search2.py`):
* exact distinguishability for deterministic 2-approximation:
  prefixes and suffixes of length m over an m-letter alphabet,
  two prefixes distinguishable when some suffix makes the LIS
  lengths differ by a factor > 2 — greedy clique size only 2 for
  m = 3 and m = 4, so no useful lower bound at accessible sizes.
  A first run including m = 5 was killed incomplete with no output
  captured, and a rerun timed out at 100 s after m = 4; both
  disclosed, neither used beyond the m = 3, 4 figures.
* reservoir-sampling estimators (sample sizes 16/64/256, 200
  trials): on a random permutation of length 1000 (L = 56) sample
  LIS means 5.7/12.9/27.8 — a polynomial loss; on 32 decreasing
  blocks (L = 32) means 12.8/28.1/32.0; increasing and decreasing
  inputs exact at every sample size.
* distinct patience-sorting profiles over all permutations:
  64, 128, 256 for n = 7, 8, 9.
No polylog algorithm and no polynomial lower bound was found.

Proved Lean subcases, explicitly non-progress
(`LisStreamSubcases.lean`), under own explicit definitions (LIS
length as the maximum length of a pairwise-increasing sublist):
* `lis_le_length`, `lis_eq_length_of_pairwise`, `lis_range`,
  `one_le_lis_of_ne_nil`, `lis_append_ge_left/right`: basic bounds;
* `state_ne_of_two_mul_lt`: a deterministic streaming state that
  determines a 2-approximation output for every suffix must
  distinguish two prefixes some suffix separates by a factor > 2;
* `state_range_pow_three_injective`: hence such a state function
  is injective on the prefixes `range (3^k)` — a logarithmic
  fooling family, far from the known bounds;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs53.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms [propext, Quot.sound] for
one_le_lis_of_ne_nil / lis_append_ge_left / state_ne_of_two_mul_lt,
[propext, Classical.choice, Quot.sound] for lis_range /
state_range_pow_three_injective / main_subcase.  Early runs had
proof-script errors only (sublist notation, membership-lemma form,
filter decidability coercion, a power-positivity lemma name),
fixed with no statement change; those runs' sorryAx is not
claimed.  `lake` was invoked by its elan path as it is not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 448 QUEUED behind 447.  Skip e-lis-stream as a
fresh attempt without a new algorithm or lower-bound method.
