# Physics result: monostable-homogeneous-simplex-dimension-nine

**Explicitly non-progress.** Exact Lean subcase only; existence of a
monostable homogeneous simplex in ℝ⁹ is untouched (none for d ≤ 8,
examples for d ≥ 10, d = 9 open per the brief).

For the standard regular 9-simplex (vertices `e_i`, `i : Fin 10`, in
ℝ¹⁰), every one of the ten facets is stable: the projection of the
centroid `G = (1/10, …, 1/10)` onto the affine hull of the facet
opposite `e_i` is the facet centroid (0 at `i`, 1/9 elsewhere), which
has strictly positive barycentric coordinates on the facet, and is the
closest point of that affine hull to `G` by exact orthogonality and
Pythagoras. Hence the regular simplex is not monostable. Distinct
vertices are at squared distance 2.

- File: `MonostableSimplexRegular.lean` (one Lean file, Lean contract;
  no claim.json).
- Verification: Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean`
  exit 0, no `sorry`/`admit`/`native_decide`, `#print axioms` standard
  only `[propext, Classical.choice, Quot.sound]` for all headline
  theorems.
- Crowding unverified (physics desk metadata has no open-PR count;
  othersWorking 0 at lease). Handoff/review bodies not read or used;
  no upstream code read/copied; no Builds-on. Independent work.

Disclosure: the first scout hit too_many_leases;
completed iterations' leases were released before
re-scouting. Three-qubit magic purity returned
reported_solved_elsewhere at scout and was not leased.

Prepared only — not submitted upstream.
