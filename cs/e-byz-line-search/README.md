# e-byz-line-search — non-progress subcases (entry 523)

Own explicit definitions, explicitly non-progress; the optimal
competitive ratio for linear search with 3 robots, 1 Byzantine
(catalogue known: lower ≈ 5.23, upper 7.437011, May 2026,
improving 8.653055) is untouched. No improved strategy and no
lower-bound argument is formalised.

Proved: two distinct claimants include an honest robot
(`exists_honest_of_two_claimants`); two agreeing claims certify the
target if honest robots only claim the target
(`eq_target_of_two_claims`); one claim never certifies
(`one_claim_not_certify`); unit-speed reachability
(`abs_pos_le_of_unit_speed`, `le_time_of_reach`); return-trip and
excursion lower bounds (`return_time_ge`, `excursion_time_ge`);
three robots on two sides give a same-side pair and a minority
side (`exists_same_side`, `exists_minority_side`); doubling
excursion cost (`doubling_cost`); confirmation-trip lower bound
(`confirmation_time_ge`); catalogue-constant arithmetic
(`constants_window`, `constants_gap`). `main_subcase` combines
these.

Side probes (not formalised, byz128_search.py): a crude phase
model (return-to-origin excursions of length a^k, 2/1 side split
alternating, confirmation trip after an honest claim, false-claim
diversion costs) has worst ratio 9.874 at a = 2 with a silent
Byzantine, 13.819 with one false claim and 17.749 with a false
claim every round — all worse than the catalogue upper bound
7.437011, so the phase model is far from the known algorithms.
Single-robot doubling worst ratio 8.874 at a = 2; 2-cover of both
sides to depth d costs time/d → 8.000 at a = 2. No improved
strategy and no lower-bound argument found.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code 11
hits path/repo only (upstream statement path, dossier/data/atlas
mirrors, own Musemath mention), no `proofs/` path. Non-duplicate,
not crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
