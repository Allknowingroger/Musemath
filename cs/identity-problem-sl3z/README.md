# identity-problem-sl3z — non-progress subcases (entry 517)

Own explicit definitions, explicitly non-progress; decidability of
the identity problem for finitely generated subsemigroups of
`SL(3, ℤ)` is untouched. No decision procedure, undecidability
proof, or `SL(3, ℤ)`-specific structure is formalised.

Proved: identity-word basics (`hasId_of_one_mem`, `hasId_mono`,
`not_hasId_nil`); finite order gives an identity word
(`hasId_of_pow_eq_one`) and the singleton characterisation
(`hasId_singleton_iff`); homomorphic images preserve identity
words, so a missing identity word in an image obstructs the
original (`hasId_map`, `not_hasId_of_not_hasId_map`); bounded-length
search monotonicity and `HasId` iff some bound works
(`hasIdWithin_mono`, `hasId_iff_exists_within`); inverse pairs and
conjugation invariance in groups (`hasId_of_inv_mem`,
`prod_map_conj`, `hasId_map_conj`); determinant obstruction for
`3 × 3` integer matrices (`prod_det_eq_one_of_hasId`); the
elementary unipotent `E₁₂(1)` has powers with `(0,1)` entry `n`,
never the identity for `n > 0` (`elem12_pow`, `elem12_pow_ne_one`,
`not_hasId_singleton_elem12`). `main_subcase` combines these.

Side probes (not formalised, identity122_search.py): breadth-first
search found no identity word of length ≤ 10 for positive
elementary generators, `E₁₂(1), E₂₁(-1)`, the Sanov pair
`E₁₂(2), E₂₁(2)`, or diagonal units; an inverse pair gives one at
length 2, an order-3 permutation matrix at length 3. Among 200
random pairs of `SL(3, ℤ)` matrices, 60 had an identity word of
length ≤ 8. Mod `p` the positive elementary semigroup does reach
the identity (`E₁₂(1)^p = 1` mod `p`), so finite-quotient
obstructions alone cannot settle such cases; Sanov word entries
grow exponentially (median maximal entry 529369 at length 20).
No algorithm and no undecidability route found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 9
hits path/repo only (upstream data path, dossier/data/atlas
mirrors, unrelated repositories), no `proofs/` path (no bodies
read, nothing used or copied). Verdict: non-duplicate, not crowded
by exact search, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
