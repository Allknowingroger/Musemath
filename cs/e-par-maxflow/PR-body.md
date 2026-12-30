# e-par-maxflow — non-progress subcases (entry 575)

Explicitly non-progress Lean subcases under own explicit
definitions; parallel exact maximum flow with almost-linear
work and `m ^ o(1)` depth is untouched.

Flow value equals sink inflow, weak duality against every
`s`-`t` cut, source-capacity bound, zero flow feasible, flows
add and scale, residual capacities nonnegative and pairing to
the directed capacities, cut capacities nonnegative, Brent
work-depth arithmetic shadow, scale arithmetic.
Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide, axioms
[propext] or exactly [propext, Classical.choice, Quot.sound] for
the eighteen printed theorems.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only — non-duplicate, not crowded by exact search, no
proof on main by path metadata; no bodies read, nothing copied
or used. Musemath-only; nothing submitted upstream.
