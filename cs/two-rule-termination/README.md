# two-rule-termination — subcases (entry 443, non-progress)

Stated problem (CS, Lean-check): is termination of a two-rule
string rewriting system decidable?  The Lean file uses its own
explicit definitions (`Step`, `Infinite`, `weight`) and is not
claimed as a proof of the posed target; decidability in general
is untouched.  The extracted statement was a placeholder
skeleton, withheld.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (data, security, parallel, online, type, proof,
complexity, strings; Lean-check), statement lines only via
allowlist extraction, lease IDs saved immediately
(leasescs48.log); 34 scout releases ok=True (b/e
nothing_matches twice, c stopped after two held_elsewhere,
h nothing_matches with one JSONDecodeError deal, no lease
saved for those), othersWorking 0, crowding unverified.
Structural candidates included deterministic dictionaries,
P-matrix LCP, dynamic connectivity/matching, FLIP Max-Cut
smoothed complexity, chromatic number in 2^n, VOLUME gap,
CCV in NC, set-agreement registers, ATSP subtour factor two,
online makespan many machines, Santa Claus LP gap,
C/K-reducibility, lambda-74-bits, C² interpolants, K-degrees,
positivity of linear recurrences, BPP in subexponential time,
MCSP and permanent FPTAS, all open research/unformalized,
analysed and released with no claim; dead ends incl.
single-axiom-implication-negation-21 avoided as chosen target.

Search (side probes, not formalised except the elementary
criteria; `tworule48_search.py`, `tworule48_search2.py`):
* Exhaustive classification of all 3,486 unordered pairs of
  distinct binary rules with |l| ≤ 2, |r| ≤ 3: 91 pairs both
  length-reducing; 560 have a positive linear weight
  certificate (exact interval test on the weight ratio);
  2,564 are nonterminating by a self-embedding derivation
  w ⇒+ v with w a factor of v (seeds |w| ≤ 4, length cap 10,
  depth 12); 271 unresolved by those criteria.  A deeper
  embedding search on the 271 (seeds |w| ≤ 6, cap 14,
  depth 20) resolved none of them.
* Random larger systems (|l| ≤ 3, |r| ≤ 4, 3,000 samples):
  93 / 515 / 1,905 / 487 in the same categories.
* An earlier cycle-only loop search found cycles for only
  203 of the exhaustive pairs, missing growing
  nontermination such as 0 → 01; replaced by the embedding
  criterion above, disclosed.
No decidability route and no undecidability gadget was found;
the unresolved systems are where termination, if it holds,
needs a measure beyond positive letter weights.

Proved Lean subcases, explicitly non-progress
(`TwoRuleSubcases.lean`):
* `no_infinite_of_measure`: a natural-valued measure strictly
  decreasing along every step rules out an infinite sequence;
* `no_infinite_of_length_lt`: both rules length-reducing
  implies no infinite sequence;
* `no_infinite_of_weight_lt`: a letter weighting making both
  right-hand sides lighter implies no infinite sequence;
* `length_eq_of_length_preserving` /
  `exists_repeat_of_length_preserving`: length-preserving
  steps preserve length, so an infinite sequence over a
  finite alphabet repeats a word;
* `example_growing_infinite`: 0 → 01, 1 → 1 has the infinite
  sequence 0, 01, 011, …;
* `example_loop_infinite`: 0 → 1, 1 → 0 loops;
* `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs48.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms [propext, Quot.sound]
for most printed theorems, [propext] for `weight_append` and
`example_growing_infinite`, [propext, Classical.choice,
Quot.sound] for `exists_repeat_of_length_preserving`.  Early
runs had proof-script errors only (finite pigeonhole lemma
name and subtype finiteness instance, fixed via the
fixed-length word-to-function encoding) and one
lake-not-on-PATH invocation before checking, fixed with no
statement change; those runs' sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  No handoffs/reviews/
proof bodies were read or used, nothing inadvertently seen.
Nothing submitted upstream (no fork); Musemath entry 443 QUEUED
behind 442.  Skip two-rule-termination as a fresh attempt
without a measure-synthesis or undecidability-gadget method.
