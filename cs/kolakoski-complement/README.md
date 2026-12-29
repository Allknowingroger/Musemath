# kolakoski-complement — subcases (entry 449, non-progress)

Stated problem (CS, Lean-check): can ones and twos be swapped in
the Kolakoski sequence?  The Lean file uses its own explicit
finite-word definitions (run expansion `expand`, complement
`comp`, Kolakoski prefix = run list a prefix of the word) and is
not claimed as a proof of the posed target; the infinite
sequence, its shifts and its density are untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24 17:04 GMT
"Double thinking time", loop restarted 2026-12-29 after the usage
reset, usage 0% at dispatch, resets 5 Jan 18:18 GMT): scout 8
sequential desk batches a–h (graphs, words, automata,
combinatorics, geometry, algorithms, codes, learning; Lean-check),
statement lines only via allowlist extraction, lease IDs saved
immediately (leasescs54.log); 37 scout releases ok=True, one scout
release (batch e deal 0, e-topp16-polygonizations) returned
ok=None twice and remains unverified, disclosed; batches g/h
stopped after two consecutive unparseable JSONDecodeError deals
each (4 such deals, no lease identifier saved, disclosed); two
explicit-lease attempts on the chosen candidate likewise returned
unparseable responses with no lease identifier saved before a
retry succeeded, disclosed.  Structural candidates (explicit
vertex expanders, Gasca–Maeztu 7, Erdős girth, Conforti–Cornuéjols,
SL(3,ℤ) subgroup membership, transitive CA mixing, Lehnert,
polyomino tiling decidability, hypergraph dualization) were
analysed and released with no claim; dead ends incl. e-lis-stream
avoided as chosen target.  kolakoski-complement, dealt in batches
b/c and released, was then leased explicitly.  othersWorking 0
throughout, crowding unverified.

Search (side probes, not formalised except the subcases below;
`kola54_search.py`):
* Kolakoski prefix generated to length 2,000,000; run-length
  encoding checked to length 100,000: runs of the word and of its
  complement both equal the original word prefix, not the
  complement — complementing keeps run lengths.
* Density of ones: 0.499976 at length 2,000,000 (0.49972 at
  100,000, 0.499986 at 1,000,000).
* The complement prefix of length 768 occurs in the original word
  within the first 20,000,000 terms, at position 12,660,271
  (lengths 100/200/500 occur at 35,062 / 121,490 / 121,490), so
  long complementary blocks do occur as shifts.
* Finite exact self-describing words exhaustively to length 8:
  only `[1]` (starting symbol 1); Kolakoski prefixes from run
  lists of length at most 12 are unique at each length attained
  (lengths 1, 3, 5, 6, 7, 9, 10, 12, 14, 15, 17, 19), and no
  complement of one is a Kolakoski prefix.
* The self-describing sequence starting with 2 differs from the
  complement already at the second term.
No answer to the posed question was found.

Proved Lean subcases, explicitly non-progress
(`KolakoskiSubcases.lean`), under own explicit definitions:
* `comp_comp`, `comp_ne_self`: swapping is an involution with no
  nonempty fixed word over `{1, 2}`;
* `comp_expand`: complementing a run expansion swaps the starting
  symbol and keeps the same run lengths;
* `length_expand`, `mem_expand`: length and entry constraints;
* `finite_self_desc`: a finite word exactly equal to its own run
  expansion is `[]` or `[1]`;
* `comp_not_self_desc`: the complement of a nonempty finite exact
  self-describing word is not self-describing;
* `comp_not_isKolaPrefix`: the complement of a Kolakoski prefix
  is not a Kolakoski prefix with the starting symbol swapped;
* `example_prefix`, `example_comp`, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs54.txt), no sorry/admit/native_decide, no linter
warnings in the final run, axioms [propext] for comp_comp /
comp_ne_self / comp_expand / length_expand /
comp_not_isKolaPrefix / main_subcase, [propext, Quot.sound] for
finite_self_desc / comp_not_self_desc / example_prefix.  Early
runs had proof-script errors only (complement unfolding in
induction steps, a missing starting-symbol hypothesis in
`mem_expand`, a renamed hypothesis, cons-injectivity form),
fixed with no statement change; those runs' sorryAx is not
claimed.  `lake` was invoked by its elan path as it is not on PATH.

Crowding unverified (no open-PR count in desk metadata),
othersWorking 0 at lease, independently written.  No
handoffs/reviews/proof bodies were read or used, nothing
inadvertently seen.  Nothing submitted upstream (no fork);
Musemath entry 449 QUEUED behind 448.  Skip
kolakoski-complement as a fresh attempt without a new method for
the infinite sequence / shift / density question.
