# g-edit-distance-constant-polylog — non-progress subcases (entry 513)

Own explicit definitions, explicitly non-progress; constant-factor
approximation of edit distance in `O(n polylog n)` time is untouched.
No approximation algorithm, running time, or lower bound is
formalised.

Proved: exact Levenshtein distance `ed` by the standard DP recursion
satisfies `ed [] b = b.length` and `ed a [] = a.length`
(`ed_nil_left`, `ed_nil_right`); deleting or inserting a head
character costs at most one more (`ed_cons_le`, `ed_cons_right_le`);
matching equal heads is free (`ed_cons_cons_self_le`); `ed a a = 0`
(`ed_self`); the length difference is a lower bound
(`length_le_ed_add`); `ed a b = 0 ↔ a = b` (`ed_eq_zero_iff`);
symmetry (`ed_symm`); `ed a b ≤ max a.length b.length`
(`ed_le_max_length`); and the block inequality
`ed (a ++ c) (b ++ d) ≤ ed a b + ed c d` (`ed_append_le`), plus a
front-insertion example with true distance `1`
(`insert_front_example`, `decide +kernel` disclosed).
`main_subcase` combines these.

Side probes (not formalised, edit118_search.py): exact DP against a
corresponding-block estimator and a greedy one-step-lookahead
alignment. On random mutated strings the block estimator's mean
ratio to the true distance was `7.0`/`4.5`/`2.8` at `n = 100`,
mutation rate `0.05`, block sizes `5`/`10`/`20`, improving only to
about `1.9` at mutation rate `0.3`; greedy mean ratio `2.2`–`3.3`,
maxima up to `17`. Adversarially, one front insertion into a
length-120 periodic string has true distance `1` but block
estimates `49`/`25`/`13`, and a periodic shift has true distance
`2` but block estimates `48`/`24`/`12`: the block estimator is
unbounded at fixed true distance. No near-linear constant-factor
algorithm and no lower bound found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0 (first title query failed
on parenthesised encoding, rerun simplified), repositories 0, code
10 hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
