# e-pm-nc — non-progress subcases (entry 504)

Own explicit definitions, explicitly non-progress; whether perfect
matching in general graphs is computable in deterministic NC is
untouched. No parallel algorithm and no lower bound is given.

Proved: a perfect matching abstracted as a fixed-point-free
involutive partner function respecting a symmetric adjacency relation.
The partner map is bijective (`partner_bijective`), every matched pair
has exactly two vertices (`pair_card`), the vertex count is even
(`exists_card_eq_two_mul`), so odd-order graphs have no perfect
matching (`not_exists_partner_of_odd`). If every vertex has its partner
as its only neighbour, the matching is unique
(`partner_eq_of_adj_unique`). The composition of two perfect matchings
fixes exactly the vertices where they share their edge
(`comp_fixed_iff`), the alternating-cycle shadow. An explicit
four-vertex matching is verified by `decide`, `main_subcase`.

Side probes (not formalised, pm109_search.py): exact perfect-matching
counts by subset DP on random graphs, n = 8..16, found perfect
matchings in 118/300 down to 10/300 instances at the tested densities;
random greedy maximal matching reached only about 0.80–0.84 of perfect
size on average. A random-weight Tutte matrix determinant modulo a
prime was nonzero in all 318 instances that had a perfect matching,
while the unweighted skew-adjacency determinant cancelled to zero on
C4 and C6 despite their two perfect matchings each. No NC algorithm
and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 11 hits
path/repo only (dossier/data/atlas mirrors and unrelated records), no
`proofs/` path (no bodies read, nothing used or copied). Verdict:
non-duplicate, not crowded by exact search, no proof on main by path
metadata; Musemath-only regardless. Nothing upstream.
