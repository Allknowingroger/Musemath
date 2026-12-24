# CS result: apn-degree-n (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(can an APN map `F₂ⁿ → F₂ⁿ` have algebraic degree `n`?).
Proved: the top ANF coefficient (xor of all values) of an
APN map equals the xor of every nonzero-direction
derivative image; it is unchanged by output constants
(even cardinality) and input bijections, and maps under
additive output maps; a bijective map on a group whose
elements xor to zero has top coefficient zero; dimension
two attains full degree via `(x, y) ↦ (x * y, x)`
(kernel `decide +kernel`, disclosed).  Search: exhaustive
n=2 (192 APN, all degree 2) and n=3 (688,128 APN, all
degree 2); monomial APN exponents n=3..8 complete plus
candidates n=9..12, top coefficient always 0; invertible
CCZ transforms of Gold/inverse/Kasami/Welch seeds
n=4..9, degrees at most n−1; annealed n=4 stuck at
collision excess 6 with nonzero top coefficient;
backtracking n=4 incomplete (1,242,440 APN maps, max
degree 3 so far).  No full-degree example in dimension
at least 3, no nonexistence proof.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms exactly [propext, Classical.choice, Quot.sound].
Crowding unverified, othersWorking 0, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 430 QUEUED behind 429.
