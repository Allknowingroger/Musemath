# Classical Hénon attracting periodic orbit — certified [0, 1/29], non-progress

Quantity: `θ = 1/p*`, where `p*` is the least period of an
attracting periodic orbit of the classical Hénon map
`H(x,y) = (1 + y − (7/5)x², (3/10)x)` in Hénon's trapping
quadrilateral `Q`, with `θ = 0` if there is none, as defined in
the brief.

## Claim

`θ ∈ [0, 1/29]`, explicitly **non-progress**: this is exactly the
brief's known bound. The lower end `0` is by definition (`θ ≥ 0`,
with equality iff no sink exists). The upper end `1/29` is the
brief's cited known bound — Galias and Tucker (2015): all periodic
orbits of period `≤ 28` at the classical parameters have been found
rigorously and none is a sink — cited here, not proved. Progress
would be a positive lower end (an explicit sink) or an upper end
`1/(N+1)` with `N ≥ 29` (no sink of period `≤ N` in `Q`). Neither
is claimed; whether a sink exists at all remains untouched.

## Own weaker check: no period-1 sink anywhere

A fixed point satisfies `y = (3/10)x` and
`x = 1 + (3/10)x − (7/5)x²`, i.e. `(7/5)x² + (7/10)x − 1 = 0`, so

`x = (−7/10 ± √(609/100)) / (14/5)`.

Since `(246/100)² < 609/100 < (247/100)²` (exact, checked in
`run.py`), the two fixed points have `x > 62/100` and
`x < −62/100` respectively; in particular `|x| > 62/100` for both.

The derivative `DH(x,y) = [[−(14/5)x, 1], [3/10, 0]]` has trace
`−(14/5)x` and determinant `−3/10`. By the Jury criteria, both
eigenvalues lie strictly inside the unit disc only if
`|trace| < 1 + determinant = 7/10`, i.e. `|x| < 1/4`. Since
`62/100 > 1/4`, neither fixed point is attracting: there is no
period-1 sink anywhere in `ℝ²`, let alone in `Q`. This excludes
only period 1, far short of the cited period-28 result, and is
recorded as a weaker exact check, not as progress.

Independently written; handoff/review bodies not read or used, no
upstream code read or copied, no Builds-on. Desk metadata for
physics carries no open-PR count, so crowding is unverified
(othersWorking 0 at lease).
