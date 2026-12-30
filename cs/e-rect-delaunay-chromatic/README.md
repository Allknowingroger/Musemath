# e-rect-delaunay-chromatic — non-progress subcases (entry 527)

Own explicit definitions, explicitly non-progress; the chromatic
number of rectangle Delaunay graphs (catalogue window
`exp(Ω(√log n))` to `exp(O(log n / log log n))`) is untouched.
No Delaunay adjacency, lower-bound family, or colouring algorithm
is formalised.

Proved: rectangle intersection is symmetric and reflexive
(`inter_symm`, `inter_self`); Helly property — a nonempty finite
family of pairwise intersecting axis-aligned rectangles has a
common point (`exists_common_of_pairwise`); proper colourings
relabel injectively (`proper_relabel`), colour classes are
independent (`independent_fibre`), a clique forces that many
colours (`clique_injOn`, `card_clique_le`), colour classes of size
at most `a` give `n ≤ |C| * a` (`card_le_mul_of_proper`), distinct
colours always suffice (`proper_id`), a vertex whose neighbours
use fewer than `k` colours can avoid them
(`exists_colour_avoiding`), and distinct intersecting rectangles
must differ in any such colouring (`proper_inter_ne`).
`main_subcase` combines these.

Side probes (not formalised, rect132_search.py): random
rectangle-intersection graphs had exact chromatic number equal to
clique number in sampled means (n = 18, scale 0.4: mean χ = mean
ω = 3.87, max χ 6); interval graphs satisfied χ = ω in 200/200
trials. No lower-bound family and no improved colouring found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims a stronger lower
bound was public with a Lean proof on 2026-12-13 (title only seen,
disclosed, no body read, nothing used), all-GitHub exact-ID 0,
exact-title 0, repositories 0; code 10 hits path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path. Review-crowded at exact-ID level, no proof on
main by path metadata; Musemath-only regardless. Nothing upstream.
