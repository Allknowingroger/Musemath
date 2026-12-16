# Triangular Heisenberg antiferromagnet — certified enclosure, non-progress

Interval: **e₀ ∈ [-3/4, -3/8]** (exact rational endpoints `-3/4`
and `-3/8`), for the thermodynamic-limit ground-state energy per
site of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet
on the triangular lattice, J = 1.

- Lower end: on an L×L torus the upward elementary triangles (one
  per site) partition the bond set — every nearest-neighbour bond
  is an edge of exactly one upward triangle — so
  H = Σ_upward triangles H_tri. For one triangle
  H_tri = (S_tot² − 9/4)/2 and S_tot² ≥ 3/4 (total spin 1/2 or 3/2),
  hence H_tri ≥ −3/4 and E₀(L)/L² ≥ −3/4 for every L. `run.py`
  verifies the bond partition and 3-colouring by exact counting on
  a 6×6 torus (the same local count holds for every L), the matrix
  identity H_tri = (S_tot² − 9/4 I)/2 in exact rational arithmetic,
  and S_tot² − (3/4)I ⪰ 0 by an exact rational LDLᵀ decomposition
  with nonnegative pivots.
- Upper end: the lattice is 3-colourable; take the product state
  with each spin coherent along one of three coplanar unit vectors
  at mutual 120°, by colour. Then ⟨S_i⟩ = n_colour/2 and every bond
  (endpoints always differently coloured) has
  ⟨S_i·S_j⟩ = cos(120°)/4 = −1/8. With 3 bonds per site the energy
  per site is exactly −3/8 (on tori with L divisible by 3), so
  e₀ ≤ −3/8 variationally.

## Honest caveat — explicitly not progress

The brief records known bounds −0.64135 ≤ e₀ ≤ −0.51804, numerics
near −0.550, and progress as a lower end ≥ −0.60 or an upper end
≤ −0.53. The interval [-3/4, -3/8] is far weaker at both ends; it
is an elementary enclosure only and determines nothing about the
true value beyond containing it.

Duplicate/crowding disclosure: crowding unverified (desk metadata
for physics carries no open-PR count; 8 candidate problems were
scouted by explicit lease — triangular/square Heisenberg and
Hénon othersWorking 0, four candidates held by this handle's own
earlier scout leases, since released, and planar-XY initially
blocked by too_many_leases). Handoff/review bodies were not read
or used; no upstream code was read or copied. Prepared for
Musemath only — not submitted upstream.
