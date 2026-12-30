# two-head-two-way-nondeterminism — non-progress subcases (entry 501)

Explicitly non-progress; own explicit definitions, not claimed as the
posed target. Whether nondeterministic two-way two-head finite
automata are more powerful than deterministic ones is untouched: no
separating language and no deterministic simulation.

Proved: reachability transitivity; acceptance monotone in the
accepting set; each head moves at most one cell per step and at most
`k` cells in `k` steps; deterministic runs are exactly iterates of
the step function and unique for a deterministic step relation;
head-swap symmetry for symmetric transition relations; a stationary
second head never moves; at most `|Q| * (n + 2)^2` configurations on
a tape of `n + 2` cells; a shortest accepting run exists whenever
any accepting run does.

GitHub all-search exact ID/title metadata only: upstream exact-ID 0,
all-GitHub exact-ID 0, exact-title 0, repositories 0, code 13 hits
path/repo, including variant proof paths
`proofs/two-head-two-way-nondeterminism.R1.H1.lean` and
`proofs/two-head-two-way-nondeterminism.R2.H1.lean` upstream (no
bodies read, nothing used or copied). Crowded/duplicate at variant
level upstream, no exact-ID proof path; Musemath-only regardless.
Nothing upstream.
