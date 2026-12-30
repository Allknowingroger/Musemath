# e-freezetag-ratio — non-progress subcases (entry 518)

Own explicit definitions, explicitly non-progress; the Euclidean
freeze-tag wake-up ratio is untouched. No wake-up strategy, ratio
upper bound, or lower-bound construction is formalised.

Proved: rank zero forces the source
(`eq_source_of_rank_eq_zero`); every valid parent schedule wakes
each robot no earlier than its source distance
(`dist_source_le`, by parent-chain induction and the triangle
inequality), hence wake times are nonnegative and any makespan
dominates every source distance; a robot at positive distance from
its parent wakes strictly later (`parent_time_lt`); coincident
points admit the constant-zero schedule
(`validSchedule_coincident`); awake counts at most double per round
(`awake_le_pow_mul`), so waking `m` robots from one needs
`m ≤ 2^k` rounds (`le_pow_of_awake`); the one-sided line chain has
source distance exactly `i` and step distance `1`
(`line_dist_source`, `line_step_dist`); arithmetic of the known
lower-bound constant: `3.828 < 1 + 2√2 < 3.830` and the catalogue
gap to `4.31` is between `0.480` and `0.482`
(`sqrt_two_bounds`, `lower_constant_bounds`,
`catalogue_gap_bounds`). `main_subcase` combines these.

Side probes (not formalised, freeze123_search.py): greedy
nearest-asleep assignment in the unit square had makespan /
max-source-distance mean 1.186 / 1.187 / 1.116 / 1.065 at
n = 10 / 20 / 40 / 80 (max 1.670); one-sided line points tight
against the distance bound; points on a unit circle around the
source took greedy time 3.431–3.904 for n = 8–64 against distance
bound 1; two far clusters essentially tight. No strategy with a
proved ratio and no lower-bound family found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
1 open review issue (title claims an improved ratio via a
certificate — title only seen, no body read, nothing used),
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (dossier/data/atlas mirrors, own Musemath
mention), no `proofs/` path. Verdict: review-crowded at exact-ID
level, no proof on main by path metadata; Musemath-only
regardless. Nothing upstream.
