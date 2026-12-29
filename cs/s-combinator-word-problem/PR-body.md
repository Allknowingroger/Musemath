# CS result: s-combinator-word-problem (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(decidability of convertibility of closed S-terms, open since
Barendregt 1975).
Proved: a step never decreases the leaf count (increase
`leaves z - 1`); normal-form classification (`S`, `S x`,
`S x y` with normal arguments); parallel-reduction diamond
and confluence; convertible terms have a common reduct;
uniqueness of normal forms; `S` not convertible to `S S`;
convertibility of two normalising terms iff their normal
forms agree.  Pairs with a non-normalising side are untouched.
Search (double thinking time): every term with at most 6
leaves normalises uniquely within leaf cap 12; at 7 leaves
127/132 normalise within cap 18 and two 7-leaf terms blow
past 100,000 leaves in about 191 steps; convertibility
components to 5 leaves (cap 10) contain no two normal forms;
random leftmost-outermost normalisation 379/500, 49/500,
0/500 at 10/20/40 leaves.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms none/[propext, Quot.sound]/[propext, Classical.choice,
Quot.sound] as printed.  Crowding unverified, othersWorking 0,
independently written, handoffs not read or used.  Nothing
submitted upstream (no fork); Musemath entry 439 QUEUED
behind 438.
