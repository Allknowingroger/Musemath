# e-telephone-broadcast-approx — non-progress subcases (entry 509)

Own explicit definitions, explicitly non-progress; whether telephone
broadcasting admits a constant-factor approximation algorithm is
untouched. No approximation algorithm and no hardness result is
proved.

Proved: a round assigning newly informed vertices injectively to
previously informed callers at most doubles the informed set
(`card_le_two_mul_of_inj`, `card_step_le`); iterating, `t` rounds
inform at most `2 ^ t` times the initial set (`card_le_pow_mul`), so
informing `n` vertices from one source needs `n ≤ 2 ^ t`
(`le_pow_of_complete`); if more vertices are newly informed than were
informed, two share a caller (`exists_shared_caller`); informed
vertices are within walk distance `t` of the source
(`reachN_of_mem`); informed sets grow monotonically
(`subset_mono`); a one-at-a-time schedule gains at most one vertex
per round (`card_le_add_of_single`). `main_subcase` combines these.

Side probes (not formalised, telephone114_search.py): exact optimum
by BFS over informed subsets versus a max-outdegree greedy schedule
on random connected graphs — greedy/optimum mean 1.152 (max 1.667)
at `n = 8`, 1.022 (max 1.250) at `n = 10`, 1.056 / 1.006 (max
1.250) at `n = 12`. Structured cases: path and star on 12 vertices
need 11 rounds, complete graph 4, cycle 6, `3 × 4` grid 5, binary
tree on 15 vertices greedy 6. No constant-factor guarantee and no
gap family found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
