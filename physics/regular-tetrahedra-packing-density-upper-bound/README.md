# Regular tetrahedra packing density — certified [4000/4671, 1], non-progress

Quantity: phi_T, supremum of upper densities of packings of R^3 by
non-overlapping congruent regular tetrahedra (translations and
rotations allowed), as in the brief.

## Claim and honesty label
Certified enclosure **[4000/4671, 1]**, explicitly **non-progress**:
progress means an upper end substantially below 1 (e.g. <= 0.99) or
a lower end above 4000/4671. Neither holds. The brief's best proved
upper bound 1 - 2.6e-25 (Gravel, Elser and Kallus 2011) is far
stronger than the upper end here.

- Lower end 4000/4671 ≈ 0.856347: the brief's explicitly allowed
  cited end (Chen, Engel and Glotzer 2010 double-tetrahedron dimer
  crystal), cited, not proved here.
- Upper end 1: trivial. Tetrahedron interiors are disjoint, so the
  volume fraction occupied in any bounded region is at most 1;
  hence every packing's upper density is <= 1 and phi_T <= 1.

## Own weaker enclosure [1/3, 1]
The tetrahedron with vertices (0,0,0), (1,1,0), (1,0,1), (0,1,1)
is regular: every squared edge length is 2 (checked exactly in
run.py). It lies in the unit cube [0,1]^3, and its volume is
|det((1,1,0),(1,0,1),(0,1,1))|/6 = 2/6 = 1/3. Translating by Z^3
places one copy in each unit cube; distinct cubes have disjoint
interiors, so the translates form a packing of density exactly
1/3. Hence phi_T >= 1/3 by own construction — weaker than the
cited 4000/4671, and not used for the claimed lower end.

## Verification
run.py checks all exact rational/integer arithmetic above (edge
lengths, containment, determinant, volume, non-progress bars) and
prints the claimed interval. Checker verdict recorded by parent
workspace in checker-output-31.txt.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified;
othersWorking was 1 at lease.
