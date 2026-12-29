# s-combinator-word-problem — subcases (entry 439, non-progress)

Stated problem (CS, Lean-check): S-terms are binary trees whose
leaves are all the constant `S`; one rewrite step replaces a
subterm `S x y z` anywhere by `x z (y z)`; two S-terms are
convertible if connected by a finite chain of forward/backward
steps.  Is convertibility of closed S-terms decidable?
(Barendregt 1975, RTA problem 97; normalisation decidable by
Waldmann, convertibility open.)  The Lean file uses its own
explicit definitions (`Term`, `Step`, `Steps`, `Conv`, `Normal`)
and is not claimed as a proof of the posed target; the general
decidability question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (approximation, distributed, quantum, logic,
geometry, codes, algorithms, combinatorics; Lean-check),
statement lines only via allowlist extraction, lease IDs saved
immediately (leasescs44.log); 48 scout releases ok=True
(several `held_elsewhere` deals with no lease, batches a/d/h
stopped after two consecutive desk errors, one JSONDecodeError
deal in batch f with no lease saved), othersWorking 0,
crowding unverified.  Structural candidates included telephone
broadcasting, ATSP subtour, online makespan, CCV/sandpile/DFS
in NC, quantum class separations, two-rule termination,
polyomino tiling and rectangle Delaunay chromatic number, all
open research, analysed and released with no claim; dead ends
incl. pure-dejean-words-all, APN and Legendre pair 115 avoided.
Chosen s-combinator-word-problem by explicit lease.

Search (side probes, not formalised except the explicit
examples): normal-term counts by leaf number 1..6 are
1, 1, 2, 4, 9, 21.  Every term with at most 6 leaves reaches a
normal form with forward closure (leaf cap 12) untruncated and
exactly one normal form; at 7/8/9 leaves, 127/132, 352/429 and
989/1430 terms reach a unique normal form within leaf cap 18,
the rest truncating.  Of the five 7-leaf truncating terms,
three normalise at 40–41 leaves, while
`(((((S S) S) (S S)) S) S)` and `(((((S (S S)) S) S) S) S)`
blow past 100,000 leaves within about 191 leftmost-outermost
steps without normalising.  Convertibility components among
terms of at most 5 leaves (BFS with leaf cap 10): 18 components
from 23 terms, none containing two normal forms.  Random terms:
leftmost-outermost reduction normalised 379/500 (10 leaves),
49/500 (20 leaves) and 0/500 (40 leaves) within the step/leaf
caps.  Left-spine terms `S^n` have Fibonacci-sized forward
closures (89 reducts at n = 12) and a unique normal form with
n leaves.  One first combined search run timed out at 280
seconds with buffered output lost and was rerun in smaller
pieces; its results are not used.  No decidability route for
non-normalising pairs was found.  No handoffs/reviews/proof
bodies were read or used, nothing inadvertently seen.

Proved Lean subcases, explicitly non-progress
(`SCombinatorSubcases.lean`):
* `step_leaves`, `step_leaves_mono`, `steps_leaves_mono`: a
  step never decreases the leaf count; the increase is
  `leaves z - 1` for the duplicated third argument `z`;
* `normal_S`, `normal_app_S`, `normal_app_app_S`,
  `not_normal_redex`, `normal_classify`: a normal S-term is
  `S`, `S x`, or `S x y` with normal arguments;
* `par_diamond`: diamond property of parallel reduction
  (Tait–Martin-Löf), via `par_S`/`par_app_S`/`par_app_app_S`
  classification lemmas;
* `confluence`: two reducts of a term have a common reduct;
* `conv_common_reduct`: convertible terms have a common
  reduct;
* `normal_eq_of_conv`: convertible normal terms are equal
  (uniqueness of normal forms);
* `not_conv_S_app_S`: `S` is not convertible to `S S`;
* `conv_iff_normal_eq`: if `a` reduces to a normal `n` and
  `b` to a normal `m`, then `a` and `b` are convertible iff
  `n = m` — convertibility is decided whenever both sides
  normalise; pairs with a non-normalising side are untouched;
* `example_step`, `example_growth`, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs44.txt), no sorry/admit/native_decide, no
linter warnings in the final run, axioms: none for
`normal_classify`/`par_diamond`/`confluence`/
`conv_common_reduct`/`normal_eq_of_conv`/`not_conv_S_app_S`/
`conv_iff_normal_eq`/`example_step`/`example_growth`,
[propext, Quot.sound] for `step_leaves`,
[propext, Classical.choice, Quot.sound] for `main_subcase`.
Early runs had proof-script errors only (a `rfl` leaf-count
base case, and a termination failure in the diamond proof
fixed by routing the app/root critical pair through the
induction hypothesis); those runs' sorryAx is not claimed.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0, independently written.  Nothing submitted
upstream (no fork); Musemath entry 439 QUEUED behind 438.
Skip s-combinator-word-problem as a fresh attempt without a
new method for convertibility of non-normalising terms.
