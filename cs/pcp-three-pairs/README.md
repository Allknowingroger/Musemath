# pcp-three-pairs — subcases (entry 428, non-progress)

Stated problem (CS, Lean-check): is Post's correspondence
problem with three pairs decidable? Two pairs are decidable
and five are not; three pairs is open. The Lean file uses its
own explicit definitions (`topConcat`, `botConcat`,
`IsSolution`, `HasSolution`). Not claimed as a proof of the
posed target; decidability for three pairs is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (approximation, distributed, quantum, logic,
geometry, learning, codes, algorithms; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs33.log); 54 scout releases ok=True
(batch a stopped after two held_elsewhere errors; batch g
began with three JSONDecodeError deals, no lease saved for
those, then dealt normally), othersWorking 0, crowding
unverified. Structural candidates included ATSP subtour
factor two, Santa Claus configuration-LP gap, S-combinator
word problem, triangulation dilation, ReLU minimal width
(5,3), binary q-Fano plane, Shellsort/Pratt and splay-split,
all open research, analysed and released with no claim; dead
ends incl. fractran-23-no323 avoided. Stored catalogue reused
for the chosen candidate. Chosen pcp-three-pairs, explicit
lease prefix f170277c, ID matched character-for-character,
othersWorking 0, points 107, crowding unverified,
PLAN #3094105, result #3094264, working lease released
ok=True (55 releases ok=True total). Extracted statement was
a placeholder skeleton, withheld.

Search/analysis (side probes, not formalised except the
explicit example): difference-graph BFS (state = excess suffix
on top or bottom). Systematic: all 8,436 three-pair instances
over binary words of length ≤ 2 — 3,936 with a solution
(longest shortest solution 5), 4,470 with closed difference
graph and no solution (largest closed graph 2,046 states),
30 hitting the depth cap. Random: 180,000 instances (binary/
ternary, word lengths 1–6) — best shortest solution 30 before
genetic search; 103,766+50,055 closed no-solution in the two
runs, a few hundred depth/state caps. Hill-climbing from the
length-28 instance `(110,0), (0,0011), (0,1)` never improved
it in 4,000 mutations. Genetic search (population 60, 300
generations) reached shortest solution 49 for
`(1111111,111), (00,0000000), (0,11111)`, a counter-like
instance, formalised below; no undecidability gadget or
decidability route emerged — long solutions came from
near-unary counting structure, exactly the regime the unary
subcase below settles. Marked instances (first letters of
tops distinct, bottoms distinct, ternary): 20,000 sampled,
all closed or solved within 60 difference states, longest
shortest solution 4, consistent with marked PCP being
decidable. Ternary length ≤ 2 sample of 60,000: longest
shortest solution 4.

Proved Lean subcases, explicitly non-progress:
- `no_solution_of_forall_length_lt` /
  `no_solution_of_forall_length_gt`: if every pair is strictly
  shorter on one side, no solution;
- `one_pair_solution_iff`: `[(u, v)]` has a solution iff
  `u = v` (the one-pair problem is settled);
- `solution_of_mem_eq`, `hasSolution_append_left`,
  `hasSolution_swap`: equal pair solves; enlarging the
  instance and swapping top/bottom preserve solutions;
- `first_pair_comparable`: in any solution the first pair's
  words are prefix-comparable;
- `unary_solution_of_mixed`: over a one-letter alphabet, a
  pair shorter on top plus a pair shorter on bottom always
  give a solution (suitable copy counts);
- `example_solution`: the explicit instance above has a
  length-49 solution (kernel `decide +kernel` over the
  explicit sequence, disclosed; minimality from search, not
  formalised);
- `main_subcase`: combined form.
Decidability for three pairs is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs33.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms none for `hasSolution_append_left`, [propext] for
`solution_of_mem_eq`, `first_pair_comparable` and
`example_solution`, [propext, Quot.sound] for the length-sign,
swap and unary theorems, [propext, Classical.choice,
Quot.sound] for `one_pair_solution_iff` and `main_subcase`.
Compile disclosures: early runs proof-script errors only
(swap simp normal form, map_const goals, take lemmas, prefix
unfolding, replicate recursion, smul form, decide recursion
depth fixed by `decide +kernel`), fixed with no statement
change, those runs' sorryAx not claimed; one unbounded
reconstruction BFS was killed and rerun with the difference
cap, disclosed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen. Nothing submitted upstream
(no fork). Musemath entry 428 QUEUED behind 427.
