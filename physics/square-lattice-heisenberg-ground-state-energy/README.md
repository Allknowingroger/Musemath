# Square-lattice Heisenberg antiferromagnet — certified enclosure, non-progress

Interval: **ε₀ ∈ [-3/4, -13/24]** (exact rational endpoints `-3/4`
and `-13/24`), for the thermodynamic-limit ground-state energy per
site of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet
on the square lattice, J = 1.

- Lower end: Anderson's star bound. H = (1/2) Σᵢ H_star(i) with
  H_star(i) = Sᵢ·(sum of the four neighbour spins), since every
  bond lies in exactly two stars. The five-spin star operator
  satisfies H_star ≥ −3/2, so E₀(L)/L² ≥ −3/4 for every L.
  `run.py` verifies the bond/star counting on a 6×6 torus (the
  same local count holds for every L) and H_star + (3/2)I ⪰ 0 by
  an exact rational LDLᵀ decomposition with nonnegative pivots.
- Upper end: explicit variational state. Tile by horizontal
  dimers; on each dimer put a|↑_even ↓_odd⟩ − b|↓_even ↑_odd⟩
  (sublattice parity even/odd) with a > b > 0, a² + b² = 1,
  2ab = 1/3. Intra-dimer bonds have expectation −1/4 − ab = −5/12;
  inter-dimer bonds factorise to −(a²−b²)²/4 = −2/9 since
  (a²−b²)² = 8/9. With 1/2 intra- and 3/2 inter-dimer bonds per
  site the energy per site is exactly
  (1/2)(−5/12) + (3/2)(−2/9) = −13/24 ≈ −0.5417, improving the
  elementary Néel upper end −1/2. `run.py` verifies the bond
  counts and sublattice structure exactly and the energy algebra
  in exact rationals.

## Honest caveat — explicitly not progress

The brief's progress bars are a rigorous upper end below −0.668047
or a rigorous thermodynamic-limit lower end above −0.68, with a
goal enclosure of width 10⁻³. The interval [-3/4, -13/24] is far
weaker at both ends; it is an elementary enclosure only.

Duplicate/crowding disclosure: crowding unverified (desk metadata
for physics carries no open-PR count; 8 candidate problems were
scouted by explicit lease, all othersWorking 0, scout leases
released, then this problem leased explicitly, othersWorking 0).
Handoff/review bodies were not read or used; no upstream code was
read or copied. Prepared for Musemath only — not submitted
upstream.
