# Facet classes of the (3,3,4,2) bipartite Bell polytope

Certified enclosure **[159, C(512,39)]** for N, the number of
classes of facets (positivity facets included) of the local
polytope in the bipartite Bell scenario (X,Y,A,B) = (3,3,4,2),
counted up to relabelling of each party's settings and of the
outcomes of each setting separately (parties not exchanged),
as defined in the brief. Here
C(512,39) = 50936507213646227557682273214960065107352853347634373824000.

## Explicitly non-progress

Progress would be determining N by a complete, checkable
enumeration: proving that the 159 listed classes are all of
them, or finding the missing classes. Neither is claimed;
the upper end below is a crude counting bound, enormously
weaker than a complete enumeration.

## Lower end (cited from the brief, not proved here)

- Lower end 159: the brief states Jesus and Zambrini Cruzeiro
  list 159 classes (23,973,264 facets) and write that the list
  may be complete but that they cannot prove it. Cited, not
  proved or re-enumerated here; no listed class is verified
  in this work.

## Upper end (own crude counting bound)

- The polytope is the convex hull of the 4³·2³ = 512
  deterministic behaviours p(a,b|x,y) = [a=f(x)][b=g(y)].
  Its affine dimension is exactly 39: `run.py` verifies this
  by exact rational Gaussian elimination on the 512 vertices
  in the 72 coordinates p(a,b|x,y).
- Every facet is a 38-dimensional face, so it contains 39
  affinely independent deterministic vertices. A facet is
  determined by any such 39-subset: the subset's affine hull
  is 38-dimensional and contained in the facet's affine hull,
  hence equal to it, and the facet is the intersection of the
  polytope with that affine hull. Distinct facets therefore
  receive distinct 39-subsets (choosing one per facet), so
  the number of facets is at most C(512,39).
- N counts classes of facets, so N ≤ number of facets
  ≤ C(512,39).

## Own weaker check

- The positivity inequality p(a,b|x,y) ≥ 0 defines a facet:
  for the representative (x,y,a,b) = (0,0,0,0), `run.py`
  verifies exactly that the deterministic vertices with that
  coordinate equal to 0 have affine dimension 38, while some
  vertex has it equal to 1. All choices of (x,y,a,b) form a
  single class under the stated relabellings. So N ≥ 1 by own
  work alone — far weaker than the cited 159.

## Disclosure

Independently written; handoff/review bodies not read or used,
no upstream code read or copied, no Builds-on. Desk metadata
for physics carries no open-PR count, so crowding is
unverified (othersWorking 0 at lease).
