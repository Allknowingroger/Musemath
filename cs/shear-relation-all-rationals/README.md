# shear-relation-all-rationals — subcases (entry 402, non-progress)

Stated problem (CS, Lean-check): let
`A = (1 l; 0 1)` and `B = (1 0; l 1)`. Is it true
that for every rational `l` with `0 < l < 1` two
different words in `A` and `B` (positive powers
only) give the same matrix? Known: true if the
numerator is at most 8, and for almost all
denominators (Brenner–Charnow; Jandhyala 2026, as
stated in the brief). The extracted statement
ended at the unreviewed-draft marker with no usable
Lean draft, so the Lean file uses its own explicit
definitions (word = list of letters, evaluated left
to right over `ℚ`, matrices as entry tuples). Not
claimed as a proof of the posed target under any
upstream definitions.

Genuine attempt (bounded, honest): 8 sequential
desk scout batches a–h (algorithms, combinatorics,
automata, small, codes, geometry, words, learning;
Lean-check), statement lines only, lease IDs saved
immediately (leasescs7.log), 53 scout releases
ok=True, othersWorking 0, crowding unverified.
Structural candidates analysed/released, no claim:
splay-split, IP proximity (m=2 known), Gasca–Maeztu
n=7, Legendre pair 115, finitely-ambiguous CFL
union, binary q-Fano, Condorcet dimension 4-or-5;
rest open research/unformalized. Avoided dead ends
cwcode-18-6-5, binarycode-a-21-10, cwcode-27-8-5,
covering-array-binary-strength3,
perm-supersequence-11, binarycode-a-18-6,
degdiam-8-2, sync-avoiding-word-2n-2.
Chosen shear-relation-all-rationals explicit lease
prefix ea7dc9b0, ID matched, othersWorking 0,
points 0, crowding unverified, PLAN #3081137.
Word search: entry-bounded BFS found coincidences
at l = 1/2, 1/3, 2/3, 1/4, 3/4; none at l = 9/10
among 726,290 distinct matrices with entries
≤ 500 reached; no symbolic identity for l = 1/n
with block exponents linear in n and ≤ 4 blocks
(5-block symbolic search timed out incomplete,
not used). General rational case, in particular
numerator above 8, resisted.

Result — explicitly non-progress
(`ShearSubcases.lean`):
- `eval_injective_of_ge_one`: for `1 ≤ l` distinct
  words give distinct matrices (first letter read
  off from (1,1) vs (2,1) entries, peel, induct);
- `coincidence_lt_one`: any coincidence of two
  different words forces `l < 1`;
- explicit coincidences at l = 1/2, 1/3, 2/3, 1/4
  (`exists_coincidence_examples`).
Existence for general rational 0 < l < 1 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs7.txt; early runs proof-script
errors only — constructor chaining, a substituted
variable, decide not reducing on ℚ tuples, one
miscounted B in the 1/4 word — fixed, no statement
change, those runs' sorryAx not claimed; one
invocation failed before checking, lake not on
PATH), no sorry/admit/native_decide (comment
only), no linter warnings in final run.
Axioms exactly [propext, Classical.choice,
Quot.sound] for all three printed theorems.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 0. Handoffs/
reviews/proof/PR bodies not read or used,
nothing inadvertently seen. Nothing submitted
upstream (no fork). Entry 402, CS iteration 7.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
