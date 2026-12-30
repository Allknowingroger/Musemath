# e-topp16-polygonizations — non-progress subcases (entry 537)

Own explicit definitions, explicitly non-progress; counting simple
polygonizations of a planar point set in polynomial time (or
#P-hardness) is untouched (catalogue known: `n ^ O(√n)` algorithm,
Marx–Miltzow 2016). No counting algorithm and no hardness result
is proved.

Proved, with a polygonization shadowed by an ordering of `n`
labelled points: there are `Nat.factorial n` orderings
(`card_orders`), so any family counted among orderings has at most
that many members (`card_family_le`); reversal of an ordering is
an involution preserving length, distinctness and the vertex
multiset (`reverse_reverse`, `reverse_length`, `reverse_nodup`,
`reverse_perm`); the unordered-pair count satisfies
`2 * n.choose 2 = n * (n - 1)` (`two_mul_choose_two`) and is at
most `n ^ 2` (`choose_two_le_sq`); the diagonal count
`n * (n - 3) / 2` satisfies the matching doubling identity
(`two_mul_diagCount`); factorial growth bounds
`2 ^ (n - 1) ≤ Nat.factorial n ≤ n ^ n`
(`two_pow_pred_le_factorial`, `factorial_le_pow`); segment
midpoints are symmetric, lie between the endpoints coordinatewise,
and the diagonals of a parallelogram bisect each other
(`midpoint_comm`, `midpoint_fst_between`, `diagonals_bisect`).
`main_subcase` combines these.

Side probes (not formalised, polygon142_search.py): exact
polygonization counts by permutation enumeration with segment
intersection tests, reversal identified. Convex position: exactly
1 for n = 3..9. Random points in the unit square: mean counts
8.88 / 19.48 / 50.83 / 178.44 at n = 6 / 7 / 8 / 9 (maxima
24 / 75 / 157 / 489), far below the `(n - 1)! / 2` ordering bound.
Two jittered rows: 5 at n = 6, 26 at n = 8. Convex hull plus
centre: 6 at n = 7, 7 at n = 8. The 3×3 grid gave 8 under a
strict intersection test that also rejects collinear touching, so
collinear configurations are undercounted relative to some
definitions. No polynomial counting method and no hardness route
found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories 0;
code 11 hits path/repo only (dossier/data/atlas mirrors and an own
Musemath mention), no `proofs/` path. Non-duplicate, not crowded
by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
