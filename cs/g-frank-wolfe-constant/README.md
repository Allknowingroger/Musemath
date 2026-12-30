# g-frank-wolfe-constant — non-progress subcases (entry 520)

Own explicit definitions, explicitly non-progress; the best leading
constant for projection-free smooth convex optimisation (catalogue
known: `1/4 ≤ c ≤ 1`, classical Frank–Wolfe gives `2`, general-norm
best upper `1.91`) is untouched. No improved constant, lower-bound
family, or exact constant is formalised.

Proved: standard step size `2/(t+2)` in `(0,1]`
(`step_pos`, `step_le_one`, `one_sub_step`); one-step recurrence
shadow from descent lemma plus gap at least suboptimality
(`recurrence_of_descent`); duality-gap optimality criteria
(`optimal_of_gap_eq_zero`, `gap_nonneg_of_le`); the classical
`h t ≤ 2 * L * D^2 / (t + 2)` bound that recurrence implies
(`classical_bound`) and its eventual smallness
(`bound_lt_of_large`); segment example ratio `1`
(`segment_example`); update stays in a convex set (`update_mem`);
arithmetic of the known constants (`constants_le`,
`constants_gap`). `main_subcase` combines these.

Side probes (not formalised, fw125_search.py): Frank–Wolfe step
`2/(t+2)` on random diagonal quadratics (`L = 1`), 200 trials each.
Worst ratios `h_t (t+2) / D^2` at sampled times stayed below `0.73`
on simplices (`n = 2..20`) and below `0.43` on boxes
(`n = 2,5,10`); segment `f = x^2/2` on `[0,1]` attains ratio `1` at
`t = 0`, `0.889` at `t = 2` for `a = 0`. No improved constant and
no lower-bound family found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 10 hits, path/repo only (dossier/data/atlas mirrors, own
Musemath mention), no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
