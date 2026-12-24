# CS result: crooked-nonquadratic (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(must every crooked `F : F₂ⁿ → F₂ⁿ` be quadratic?).
Proved: derivative periodicity; crookedness invariant
under output constants and input translations; an
injective crooked map has every derivative coset not
through the origin; no derivative of a crooked map is
constant, and no affine map is crooked, when `|α| ≥ 4`;
dimension-two quadratic crooked example
`(x, y) ↦ (x * y, x)` (kernel `decide +kernel`,
disclosed).  Search: exhaustive n=3 (688,128 crooked,
all degree at most 2); Gold/`x^9` crooked quadratic
n=4..7, inverse APN not crooked in odd dimension;
coordinate-swap CCZ transforms n=5,7,9 and 40,000
block-triangular Gold transforms n=5,7 produced crooked
functions only of degree 2; unrestricted random CCZ
transforms produced no valid function; annealed n=5
search timed out after three restarts returning to
quadratic crooked tables.  No non-quadratic example, no
nonexistence proof.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext] / [propext, Classical.choice, Quot.sound].
Crowding unverified, othersWorking 0, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 431 QUEUED behind 430.
