# crooked-nonquadratic — subcases (entry 431, non-progress)

Stated problem (CS, Lean-check): `F : F₂ⁿ → F₂ⁿ` is crooked
if for every nonzero `a` the derivative image
`{F(x)+F(x+a) : x}` is an affine hyperplane; all known
crooked functions are quadratic.  Does a non-quadratic
crooked function exist?  The Lean file uses its own explicit
definitions (`deriv`, `IsCrooked` as derivative image exactly
a coset `{y | φ y = c}` for a nonzero additive functional
`φ`, `IsQuadratic` as second derivative independent of base
point).  Not claimed as a proof of the posed target; the
general question is untouched.

Genuine attempt (bounded, honest; user steer 2026-12-24
17:04 GMT "Double thinking time" — roughly double
analysis/search before settling): scout 8 sequential desk
batches a–h (sorting, graphs, automata, codes, geometry,
algorithms, combinatorics, words; Lean-check), statement
lines only via allowlist extraction, lease IDs saved
immediately (leasescs36.log); 47 scout releases ok=True
(batch a nothing_matches twice; several held_elsewhere
deals, no lease; one JSONDecodeError deal, no lease saved),
othersWorking 0, crowding unverified.  Structural
candidates included explicit vertex expanders, triangle
removal, Gasca–Maeztu 7, MIX, finitely ambiguous CFL
union, SL(3,Z) subgroup membership, Straubing–Thérien
level 4, nonlinear-code rate, Type II [72,36,16] code,
free-set/untangling exponents, smallest grammar, splay
traversal, edit distance, Conforti–Cornuéjols, planar
3-edge-colouring, one-relation monoid and Madlener–Otto,
all open research, analysed and released with no claim;
dead ends incl. apn-degree-n, track/queue number,
Legendre pair 115, Thomasse–Charbit, primitive words,
sync-rank and shear avoided as chosen targets.
Chosen crooked-nonquadratic, explicit lease prefix
093bdf88, ID matched character-for-character,
othersWorking 0, points 65, crowding unverified,
PLAN #3096194, result note and working-lease release
recorded in POSTING-cs36.md.

Search/analysis (side probes, not formalised except the
dimension-two example): exhaustive enumeration n=3 over
all 16,777,216 maps: 688,128 crooked, every one with top
ANF coefficient 0, hence degree at most 2 (the crooked
count equals the APN count found in iteration 29).
Monomials: Gold `x^3` and `x^9` are crooked quadratic for
n=4..7 tested; inverse map is APN but not crooked in odd
dimension n=5,7 (degree n−1).  CCZ transforms: all
coordinate-swap transforms of `x^3`, `x^9` and inverse for
n=5,7,9 gave at most 3 valid functions per family, the
only crooked ones degree 2 (APN transforms of degree up
to 8 were not crooked); 40,000 block-triangular transforms
`x ↦ x + M·F(x)` of Gold for n=5,7 gave 1,032 and 247
valid functions, all crooked and all degree exactly 2;
unrestricted random invertible graph transforms (60,000
trials n=5, 20,000 n=7) produced no valid function at
all, disclosed.  Annealed table search n=5 (cost = APN
collision excess plus hyperplane defect, perturbed Gold
starts) timed out at 280 s after three completed restarts,
each returning to cost 0 with degree 2; n=7 restarts were
not reached, disclosed, incomplete runs not used.
No non-quadratic crooked example and no proof that none
exists.

Proved Lean subcases, explicitly non-progress:
- `deriv_add_self`: the derivative is periodic with
  period `a`;
- `crooked_add_const`, `crooked_comp_add_const`:
  crookedness is unchanged by output constants and input
  translations;
- `crooked_injective_coset_eq_one`: an injective crooked
  map has every derivative coset not through the origin
  (`c = 1`);
- `exists_ne_zero_mem_ker`, `deriv_not_const_of_crooked`:
  a nonzero functional on a group with at least four
  elements has a nonzero kernel element, so no derivative
  of a crooked map is constant then;
- `not_crooked_affine`: no affine map is crooked when
  `|α| ≥ 4`;
- `example_two_crooked`, `example_two_quadratic`:
  `(x, y) ↦ (x * y, x)` on `ZMod 2 × ZMod 2` is quadratic
  and crooked in the concrete image-cardinality/
  affine-closure sense `CrookedTwo` (kernel
  `decide +kernel`, disclosed);
- `main_subcase`: combined form.
The general question is untouched.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(checker-output-cs36.txt in the CS workspace), no
sorry/admit/native_decide, no linter warnings in the
final run.  Axioms: [propext] for `deriv_add_self`,
[propext, Classical.choice, Quot.sound] for the other nine
printed theorems.  Compile disclosures: early runs had
proof-script errors only (exponent-two hypothesis
inclusion, rewrite directions, Decidable instance for the
concrete predicate, unused-variable warnings; a
dimension-two classification by `decide` over all maps
was attempted, OOM-killed, and dropped with no claim),
fixed with no statement change, those runs' sorryAx not
claimed.
No handoffs, reviews, proof or PR bodies read or used;
nothing inadvertently seen.  Nothing submitted upstream
(no fork).  Musemath entry 431 QUEUED behind 430.
