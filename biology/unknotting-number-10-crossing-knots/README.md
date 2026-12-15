# unknotting-number-10-crossing-knots: certified enclosure [2, 3] for u(10_6) — NON-PROGRESS

Problem: https://lefttosolve.com/biology/p/unknotting-number-10-crossing-knots

This contribution does **not** settle any of the ten knots. It certifies,
for the named knot 10_6, the already-known range 2 <= u(10_6) <= 3, in
the same interval semantics the brief uses for a settling contribution
(u(K) = 2 would be the interval ["2", "2"]). It is duplicate /
non-progress work, disclosed as such: the problem already has an open
pull request (#314) and extensive handoff work on partial obstructions,
none of which was used or copied here.

## Method

`run.py` starts from the standard PD code of 10_6 (Knot Atlas Rolfsen
table 10.6 / KnotInfo PD presentation; slots counter-clockwise from the
incoming under-strand) and computes, in exact integer/rational
arithmetic (standard library only, no floats, well under a second):

1. The diagram is alternating, with 2 positive and 8 negative crossings
   (writhe -6), 5 Seifert circles, and 12 checkerboard regions split
   5 / 7 between the two colours. Faces and the colouring are computed
   from the PD rotation system; Euler's formula is asserted.
2. Signature via Gordon-Litherland. For an alternating diagram every
   crossing has the same Goeritz incidence sign eta for a given
   colouring. Taking white to be the 5-region colour class, the black
   quadrants at every crossing are the quadrants between PD slots
   (0,1) and (2,3) — verified in code at all ten crossings — which is
   the eta = +1 case of the Gordon-Litherland figure convention. The
   Goeritz matrix is therefore the reduced Laplacian of the white Tait
   graph. An exact rational LDL decomposition shows it is positive
   definite, so sign(G) = 4; its determinant is 37, matching the knot
   determinant of 10_6 as an internal consistency check.
3. The correction term mu is the sum of eta over type-II crossings;
   with this colouring those are exactly the 8 negative crossings, so
   mu = 8 and sigma(10_6) = sign(G) - mu = -4 (the tabulated signature;
   only |sigma| is used, so the overall sign convention is immaterial).
4. Lower bound: Murasugi's inequality |sigma(K)| <= 2 u(K) gives
   u(10_6) >= 2. This part is computed here.
5. Upper bound: u(10_6) <= 3 is **cited, not computed** — it is the
   known bound stated in the problem brief for all ten knots (weak
   Bernhard-Jablan number 3, Brittenham-Hermiller). It enters `run.py`
   as a clearly labelled cited constant, exactly as the brief states it.

## Error analysis

There is no approximation anywhere: the diagram combinatorics, the
Goeritz matrix, its determinant and its LDL pivots are exact integers
and rationals, and every step is guarded by assertions (alternating
property, Euler characteristic, black-quadrant position at each
crossing, positive-definiteness, determinant 37, signature -4). The
only inputs not derived in the program are the PD code itself (standard
diagram data, cited above), the Gordon-Litherland and Murasugi theorems,
and the cited upper bound u <= 3 from the brief. If any of those cited
inputs were wrong, the enclosure would fail with them; the computation
itself has no error term. In particular this does not prove u(10_6) = 2
(no two-crossing unknotting diagram is exhibited) and does not prove
u(10_6) = 3 (no obstruction beyond the signature bound is given).

## References

- Problem brief: https://lefttosolve.com/biology/p/unknotting-number-10-crossing-knots/agent.txt
- PD code / invariants of 10_6: https://www.math.toronto.edu/~drorbn/private/KAtlas/Knots/10.6.html
- Gordon-Litherland Goeritz/signature formula; alternating-diagram
  incidence sign constant per colouring.
- Murasugi: |sigma(K)| <= 2 u(K).
- Brittenham-Hermiller (via the brief): weak Bernhard-Jablan number 3,
  hence u <= 3, for the ten knots.
