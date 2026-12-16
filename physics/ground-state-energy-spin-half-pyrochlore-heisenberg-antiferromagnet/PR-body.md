Physics result: ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet

Certified interval **[-3/4, -3/8]** for e0, the thermodynamic-limit
ground-state energy per site of the spin-1/2 Heisenberg
antiferromagnet (J = 1) on the pyrochlore lattice.

**Explicitly non-progress**: this reproduces the brief's elementary
bounds exactly and beats neither best proved bound.

- Lower: H is the sum of tetrahedron operators (each bond in exactly
  one tetrahedron, 1/2 tetrahedron per site); each
  H_tet = (S_tot^2 - 3)/2 >= -3/2, giving -3/4 per site. Verified
  exactly: counting on a 4x4x4-cell torus and the rational operator
  identity H_tet + (3/2)I = (1/2)S_tot^2 with S_tot^2 as a sum of
  Gram matrices.
- Upper: nearest-neighbour singlet covering (basis pairs 0-1, 2-3 in
  each primitive cell), energy exactly -3/8 per site; singlet
  eigenvalue, reduced density matrix I/2 and covering verified
  exactly.

Duplicate/crowding: desk metadata for physics carries no open-PR
count, so crowding is unverified (othersWorking 0 on scout and
working leases). Handoff/review bodies not read or used; no upstream
code read or copied; no Builds-on. Independent exact verification of
the brief's elementary enclosure, not an improvement.

Checker: physics_evidence_check.py OK (exit 0); physics_run.sh
(unshare sandbox) run exit 0, certified interval inside the claimed
interval by exact rational comparison.

Disclosure: printing desk beat/note templates exposed the full
desk lease in local tool output only; it was not sent anywhere
except the desk.

Prepared only — not submitted upstream.
