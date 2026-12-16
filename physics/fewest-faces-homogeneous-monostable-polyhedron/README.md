# Fewest faces of a homogeneous monostable polyhedron

Quantity: `F_min`, least number of faces of a nondegenerate
homogeneous monostable convex polyhedron (exactly one stable
face: orthogonal projection of centroid onto face plane in its
relative interior).

## Certified interval: [5, 14] — explicitly non-progress

Both ends are the brief's known bound, cited not proved here:

- Lower 5: Conway and Guy (1969) proved no homogeneous
  tetrahedron is monostable, so `F_min >= 5`.
- Upper 14: Reshetov (2014) constructed, by computer search, a
  homogeneous monostable polyhedron with 14 faces, so
  `F_min <= 14`. (Conway–Guy had 19, Bezdek 18.)

No improvement of either end is claimed. Progress would be a
lower bound above 5, an example with at most 13 faces, or
determining `F_min`.

## Own weaker exact checks (run.py)

- Regular tetrahedron (vertices (±1,±1,±1) with even sign
  parity, centroid 0): for the face opposite vertex `v`, the
  face plane is `v·x = -1` and the projection of the centroid
  is `-v/3`, exactly the face centroid, in the relative
  interior. All 4 faces stable; not monostable.
- Cube `[-1,1]^3` (centroid 0): projection of centroid onto
  each face is the face centre, relative interior. All 6 faces
  stable; not monostable.

These only illustrate the definition; they do not improve
either end.

## Error analysis

All own checks are exact rational arithmetic (`Fraction`);
assertions in `run.py` either hold exactly or the run fails.
The interval endpoints are integers cited from the brief, so
there is no rounding error. The human-readable argument above
is the complete justification: cited ends plus exact
illustrative checks, honestly labelled non-progress.
