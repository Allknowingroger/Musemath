# one-rule-srs-termination-decidable — subcases (entry 466, non-progress)

Stated problem (CS, Lean-check): is termination of a one-rule
string rewriting system `l → r` decidable given `(l, r)`?
(RTA open problem 21b.) The Lean file uses its own explicit
definitions (words as lists, one-step rewriting by replacing
one occurrence of `l` by `r`, termination as absence of an
infinite rewrite sequence) and is not claimed as a proof of
the posed target; decidability in general is untouched.

Genuine attempt (double thinking time, usage 0% at dispatch,
resets 5 Jan 18:18 GMT): scout 8 sequential desk batches a-h
(approximation, distributed, quantum, logic, geometry,
learning, codes, algorithms; Lean-check), statement lines
only via allowlist extraction, lease IDs saved immediately
(leasescs71.log). Batch a dealt atsp-subtour-factor-two
(done, skipped) then two held_elsewhere; b 6 candidates;
c 2 then two held_elsewhere; d 7 (vass5/srs-aaa-babb/
one-rule-srs-nonlooping done, skipped); e 4, one
held_elsewhere, two unparseable JSONDecodeError deals;
f/g two unparseable deals each; h one unparseable deal then
7 candidates (e-lis-stream done, skipped). 7 unparseable
deals in total, no lease identifier saved, disclosed.
27 scout releases ok=True. Chosen
one-rule-srs-termination-decidable explicit lease b50f720f,
ID matched character-for-character, othersWorking 0,
points 107, PLAN #3358828, result note and working release
recorded in POSTING-cs71.md. Structural candidates
analysed/released, no claim: perfect matching/DFS/CCV in
NC, CONGEST SSSP, VOLUME gap, set-agreement registers,
NP outside BQP, PPT-squared dim 4, vass4-pspace,
minimal-pair-delta2-k, intensional-extensional, one/two
connected polyominoes, polycube unfolding, polygonizations,
Hamiltonian tetrahedralizations, prime construction,
MSA sum-of-pairs, P-matrix LCP, chromatic number 2^n,
edit distance.

GitHub search (all of GitHub, exact ID/title, metadata only):
all-GitHub exact-ID 0 PRs/issues, exact-title 0,
repositories 0; code search 11 hits, path/repo only —
dossier/data/catalogue/atlas mirrors elsewhere, no proofs/
path. Disclosure: the upstream-scoped tokenised search
returned 2 unrelated open review-issue titles about
srs-gebhardt problems (titles seen, no bodies read).
Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless.
No bodies/code/diffs/handoffs read, nothing copied.

Search (side probes, srs71_search.py, exact classification):
all binary rules |l|,|r| ≤ 3 (210) and ≤ 4 (930).
Letter-weight certificates settle 142/210 and 642/930;
pair-count (inversion) measures settle 156/210 and 708/930
under a bounded-context check; explicit loops/cycles settle
a further 48 and 166, leaving 20 and 122 undecided by these
methods, of which 6 and 54 are length-increasing. No
decidability algorithm and no undecidability encoding found.

Proved Lean subcases, explicitly non-progress:
terminates_of_weight_lt (letter-weight certificate);
terminates_of_length_lt; not_terminates_of_factor
(l a factor of r); not_terminates_of_eq;
not_terminates_of_left_empty; terminates_of_right_empty;
terminates_or_not_of_weight_or_factor (the two elementary
certificates are mutually exclusive and settle their union);
main_subcase.
Lean/Mathlib 4.33.1 exit 0 (checker-output-cs71.txt), no
sorry/admit/native_decide, no linter warnings final, axioms
[propext] / [propext, Quot.sound] subsets for all eight
printed theorems; early proof-script errors only
(repAppend append commutation, unused simp argument),
fixed with no statement change, those runs' sorryAx not
claimed; lake by elan path. No handoffs read/used.

Entry 466 QUEUED behind 465, no posting/card attempted;
nothing upstream. Next entry 467. Skip
one-rule-srs-termination-decidable as fresh attempt without
a new decidability algorithm or undecidability encoding.
