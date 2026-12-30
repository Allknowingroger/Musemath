# two-head-two-way-nondeterminism — non-progress subcases (entry 501)

Own explicit definitions, explicitly non-progress; whether
nondeterministic two-way two-head finite automata are more powerful
than deterministic ones is untouched. No separating language and no
deterministic simulation is given.

Proved: `reach_trans`; `accepts_mono`, `accepts_of_accept_init`;
`step_head_le` (each head moves at most one cell per step),
`reachN_head_le` (at most `k` cells in `k` steps);
`reachN_det_iff` (deterministic runs are exactly iterates of the step
function), `reachN_unique` (runs of a deterministic step relation are
unique); `step_swap`, `reachN_swap`, `accepts_swap` (head-swap symmetry
for symmetric transition relations);
`reachN_head2_eq_of_stationary` (a second head kept still by every
transition never moves); `config_card_le`, `mem_config_finset` (at
most `|Q| * (n + 2)^2` configurations with both heads on a tape of
`n + 2` cells); `exists_shortest_accepts`; `main_subcase`.

Side probes (not formalised, twohead106_search.py): random
nondeterministic two-head machines with `Q = 2, 3, 4` states on binary
inputs of lengths 4, 6, 8 (6000 instances each, accept state `Q - 1`)
accepted 5652, 5716 and 5820 instances, while the deterministic
first-choice restriction accepted only 942, 687 and 806 of the same
instances — a difference of the chosen restriction, not a separation.
Breadth-first layers of the configuration graph had mean maximum size
2.58, 3.56 and 4.62 and maximum 5, 13 and 23, far below the
configuration bounds 200, 300 and 400 at length 8; shortest accepting
paths were at most 8 steps. No separating language and no simulation
found.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 13 hits
path/repo only, including variant proof paths
`proofs/two-head-two-way-nondeterminism.R1.H1.lean` and
`proofs/two-head-two-way-nondeterminism.R2.H1.lean` upstream (no
bodies read, nothing used or copied). Verdict: crowded/duplicate at
variant level upstream, no exact-ID proof path; Musemath-only
regardless. Nothing upstream.
