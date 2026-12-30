# subgroup-membership-sl3z — non-progress subcases (entry 499)

Own explicit definitions, explicitly non-progress; decidability of
membership in finitely generated subgroups of `SL(3, ℤ)` is untouched.
No decision procedure and no undecidability reduction is given.

Proved: `memSL_one`, `memSL_mul`, `memSL_adjugate`,
`adjugate_mul_of_memSL`, `mul_adjugate_of_memSL` (determinant-one
matrices closed under identity, multiplication and adjugate inverse);
`memSL_elem12`, `memSL_elem23`, `memSL_elem13` (elementary matrices in
`SL(3, ℤ)`); `heis_mul` (Heisenberg product law), `memSL_heis`;
`commutator_elem` (commutator of simple elementary matrices is the
long-root elementary matrix); `cong_one`, `cong_mul` and a decidability
instance for the level-`m` congruence condition; `gen_mono`,
`memSL_of_gen`, `gen_pow` for the inductively generated subgroup;
`main_subcase`.

Side probes (not formalised, sl3z104_search.py): word balls of radius
at most 8 for elementary, Sanov block, Heisenberg and mixed generating
sets had sizes 1793, 13121, 1953 and 40164; random length-6 elementary
targets fell in those balls only 58, 4, 67 and 78 times out of 2000.
Congruence conditions at levels 2, 3, 5 held for random products at
rates 0.0072, 0.0014 and 0. Powers of a companion matrix: 200 distinct
powers below exponent 200, traces growing to 2090 by exponent 20. All
13120 reduced Sanov words of length at most 8 were nontrivial. No
decision procedure and no undecidability reduction found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0 (first query failed on
parenthesised title encoding, rerun simplified), repositories 0, code
9 hits path/repo only, no `proofs/` path (no bodies read, nothing used
or copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
