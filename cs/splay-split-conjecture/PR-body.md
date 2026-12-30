# splay-split-conjecture — non-progress subcases (entry 561)

Explicitly non-progress Lean subcases under own explicit
definitions; whether a splay tree can be cut completely apart
in linear time is untouched.

Root-split partition of size and keys, pieces equal to size,
one side at least half the non-root keys, rotations preserving
inorder/size, height bounds, per-cut depth-cap cost bounds
(linear from a constant cap, quadratic from the trivial cap),
and log-log scale arithmetic.
Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the ten printed
theorems.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only — review-crowded at exact-ID level: one open
review title claiming the linear split bound proved in Lean in
a public library was seen, title only, no body read, nothing
copied or used; no proof on main by path metadata.
Musemath-only; nothing submitted upstream.
