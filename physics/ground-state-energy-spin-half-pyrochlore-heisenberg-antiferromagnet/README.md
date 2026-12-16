# Pyrochlore Heisenberg ground-state energy — certified [-3/4, -3/8], non-progress

Quantity: `e0`, thermodynamic-limit ground-state energy per site of
the spin-1/2 Heisenberg antiferromagnet `H = sum S_i . S_j` (J = 1)
on the pyrochlore lattice.

## Result

Certified interval **[-3/4, -3/8]**, reproducing the brief's
elementary bounds exactly. **Explicitly not progress**: the brief
states progress means beating the best proved bounds, and neither
end here improves on the elementary enclosure the brief itself
gives.

## Lower end -3/4

Every nearest-neighbour bond lies in exactly one tetrahedron and
there is 1/2 tetrahedron per site, so on any periodic patch `H` is
the sum of the four-spin Heisenberg operators on all tetrahedra.
Each tetrahedron operator is at least -3/2, since
`H_tet = (S_tot^2 - 3)/2` (four sites with `S_i^2 = 3/4`) and
`S_tot^2 >= 0`. Hence the energy per site is at least
(1/2)(-3/2) = -3/4 on every periodic patch, and in the limit.

`run.py` verifies this exactly: tetrahedron/bond counting on a
4x4x4-primitive-cell torus (256 sites, 128 tetrahedra, 768 bonds,
each bond in exactly one tetrahedron, each site in exactly two
tetrahedra and of degree 6), and the exact rational operator
identity `H_tet + (3/2) I = (1/2) S_tot^2` with `S_tot^2` written as
an explicit sum of Gram matrices
`((2Sx)^T(2Sx) + A^T A + (2Sz)^T(2Sz))/4` (where `2Sy = iA`, `A` real
antisymmetric), hence positive semidefinite.

## Upper end -3/8

Pair the four basis sites of each primitive cell as two
nearest-neighbour dimers (basis 0-1 and 2-3, bonds of the cell's
tetrahedron) and put a singlet on each dimer. Each dimer
contributes -3/4, there is 1/2 dimer per site, and inter-dimer
bonds contribute 0 because a singlet has vanishing one-site spin
expectation (reduced density matrix I/2) and the state is a product
over dimers. This variational state, periodic with the primitive
cell, has energy exactly -3/8 per site.

`run.py` verifies the dimer covering of the counting torus (every
site exactly once, only nearest-neighbour bonds), the singlet
eigenvalue -3/4, the reduced density matrix I/2, and the vanishing
spin expectations, all in exact rational arithmetic.

## Disclosure

Duplicate/crowding status: desk metadata for physics carries no
open-PR count, so crowding is unverified; the scout and working
leases both showed othersWorking 0. Handoff and review bodies were
not read or used, no upstream code was read or copied, and there is
no Builds-on. This is an independent exact verification of the
elementary enclosure stated in the brief, not an improvement of it.
