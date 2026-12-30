# g-triangle-removal-quasipolynomial — non-progress subcases (entry 566)

Explicitly non-progress Lean subcases under own explicit
definitions; a quasipolynomial bound for the triangle removal
lemma is untouched.

Deletion-counting shadow: pairwise edge-disjoint triangles each
force a distinct deleted edge, one deleted edge per triangle
suffices (deletion sandwich), bipartite graphs are
triangle-free, at most `n choose 3` triangles, the
Ruzsa–Szemerédi progression-free construction core with exact
count `p * |A|` and density identity `δ ^ 2 = (|A| / 3) * ε`,
quasipolynomial scale arithmetic.
Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the thirteen printed
theorems.

Duplicate disclosure: all-of-GitHub exact ID/title search,
metadata only — non-duplicate, not crowded by exact search, no
proof on main by path metadata; no bodies read, nothing copied
or used.
Musemath-only; nothing submitted upstream.
