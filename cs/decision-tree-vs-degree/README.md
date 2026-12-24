# decision-tree-vs-degree — subcases (entry 423, non-progress)

Stated problem (CS, Lean-check): is deterministic query
complexity D(f) at most a constant times deg(f)^2 for every
Boolean function f? Known D(f) ≤ C·deg(f)^3, with
D(f) ≥ c·deg(f)^2 separations. Open in general. The Lean
file uses its own explicit definitions (query trees, path,
sensitivity, affine representation in two variables). Not
claimed as a proof of the posed target; neither bound is
improved.

Genuine attempt (bounded, honest): scout 8 sequential desk
batches a–h (distributed, quantum, geometry, approximation,
small, graphs, complexity, computability; Lean-check),
statement lines only via allowlist extraction, lease IDs
saved immediately (leasescs28.log); 39 scout releases
ok=True (held_elsewhere / JSONDecodeError deals with no
lease; batches a/b/e stopped after two consecutive desk
errors), othersWorking 0, crowding unverified. Structural
candidates included distributed LLL, PPT-squared d=4,
free-set exponent, disk-graph clique, Best Fit random
order, ATSP subtour factor, Legendre pair 115, decision
tree vs degree, LTF degree-1 weight and BB(2,5) machines,
all open research, analysed and released with no claim;
stored catalogue reused for the chosen candidate, dead
ends incl. greedy-superstring-ratio avoided. Side probe:
Legendre-pair length-115 annealing (60 s) best cost 624,
no pair. Exact computation of D(f) and deg(f) (Möbius
inversion; subcube DP) for every Boolean function on
n ≤ 4 variables: maximum D by degree at n=4 is
deg 1→1, 2→3, 3→3, 4→4 — no quadratic violation and far
from the known separation. Chosen decision-tree-vs-degree,
explicit lease prefix 90b16750, ID matched
character-for-character, othersWorking 0, points 0,
crowding unverified, PLAN #3091469, result #3091588,
working release ok=True (40 releases ok=True total).

Result — explicitly non-progress
(`DecisionTreeDegreeSubcases.lean`):
- `QTree.eval_eq_of_agree_on_path`: changing coordinates
  not queried on the path taken by an input does not
  change a query tree's output;
- `sensitive_subset_path` / `card_sensitive_le_depth`:
  sensitivity at any input is at most the depth of any
  query tree computing the function;
- `QTree.eval_leaf` / `QTree.eval_dictator` /
  `QTree.depth_dictator`: constants have depth 0,
  dictators depth 1;
- `affine_two_depends_one`: an affine-representable
  two-variable Boolean function (degree at most 1 in two
  variables) depends on at most one coordinate;
- `main_subcase`: the sensitivity bound and the affine
  statement combined.
General quadratic bound untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs28.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the final
run. Axioms exactly [propext] for
eval_eq_of_agree_on_path/eval_dictator, and
[propext, Classical.choice, Quot.sound] for
card_sensitive_le_depth/affine_two_depends_one/main_subcase.
Compile disclosures: first run proof-script errors only
(structural-recursion termination for eval/path with an
if-branch, fixed by matching on the queried bit; simp_all
recursion in the affine branches; linarith not splitting
the a=0/b=0 cases), fixed with no statement change, that
run's sorryAx not claimed. No handoffs, reviews, proof or
PR bodies read or used; nothing inadvertently seen.
Nothing submitted upstream (no fork). Musemath entry 423
QUEUED behind 422.
