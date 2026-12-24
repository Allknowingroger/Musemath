# one-rule-srs-nonlooping — subcases (entry 404, non-progress)

Stated problem (CS, Lean-check): for a single
string-rewriting rule `l → r`, a loop is a rewrite
sequence `w →+ p w q` (one or more steps). Is there a
single rule admitting an infinite rewrite sequence but
no loop? (McNaughton conjectured no; RTA problem 95.)
No example among all rules with `|r| ≤ 9`. The Lean
file uses its own explicit definitions (words as lists,
one-step replacement of one occurrence of `l` by `r`).
Not claimed as a proof of the posed target; the
length-increasing case is untouched.

Genuine attempt (bounded, honest): 8 sequential desk
scout batches a–h (distributed, approximation, small,
algorithms, logic, automata, complexity, geometry;
Lean-check), statement lines only, lease IDs saved
immediately (leasescs9.log), 44 scout releases ok=True,
othersWorking 0, crowding unverified. Structural
candidates online makespan, Achilles register machine,
one-rule SRS termination analysed/released; rest open
research/unformalized. Avoided dead ends cwcode-18-6-5,
binarycode-a-21-10, cwcode-27-8-5,
covering-array-binary-strength3, perm-supersequence-11,
binarycode-a-18-6, degdiam-8-2,
sync-avoiding-word-2n-2, shear-relation-all-rationals,
max-minimal-dominating-sets. Chosen
one-rule-srs-nonlooping explicit lease prefix 0d8cffeb,
ID matched, othersWorking 0, points 65, crowding
unverified, PLAN #3084089, result #3084141, working
lease released ok=True (45 releases ok=True total).
Search: binary rules |l|≤3, |l|<|r|≤5, l not a factor
of r (358 rules), BFS derivations from l and seeds of
length ≤3 capped length 22/depth 20: loop from a short
seed for 6 rules, no derivation depth ≥8 without a
loop; random ternary rules gave only short derivations.
No candidate counterexample; length-increasing case
resisted.

Result — explicitly non-progress
(`OneRuleSrsSubcases.lean`), elementary necessary
conditions:
- `no_infinite_of_length_lt`: |r|<|l| ⇒ no infinite
  rewrite sequence;
- `loop_of_infinite_of_length_eq`: |r|=|l| over a
  finite alphabet ⇒ every infinite sequence repeats a
  word, hence loops;
- `loop_of_factor`: l a factor of r ⇒ loops in one
  step from w=l;
- `necessary_of_counterexample` / `main_subcase`: a
  non-looping rule with an infinite sequence over a
  finite alphabet must satisfy |l|<|r| and l not a
  factor of r.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs9.txt; early runs proof-script
errors only — dependent induction hypothesis, missing
Finite instance for fixed-length words, rewrite
direction in the repeat cases — fixed, no statement
change, those runs' sorryAx not claimed; one linter
warning, haveI style), no sorry/admit/native_decide.
Axioms: [propext, Quot.sound]
no_infinite_of_length_lt; [propext] loop_of_factor;
[propext, Classical.choice, Quot.sound]
loop_of_infinite_of_length_eq,
necessary_of_counterexample, main_subcase.

Crowding unverified (no open-PR count in desk
metadata), othersWorking 0, points 65. Handoffs/
reviews/proof/PR bodies not read or used, nothing
inadvertently seen. Nothing submitted upstream (no
fork). Entry 404, CS iteration 9, QUEUED behind 403.
Usage ~79% at dispatch, resets 29 Dec 17:16 GMT;
end figure to be measured by parent.
