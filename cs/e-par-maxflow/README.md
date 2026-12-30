# e-par-maxflow — non-progress subcases (entry 575)

Own explicit definitions, explicitly non-progress; the posed
question — parallel exact maximum flow with almost-linear work
and `m ^ o(1)` depth (catalogue known: `Õ(mn)` work and `Õ(m)`
depth strongly polynomial; near-linear work only for dense graphs
with about `√n` depth) — is untouched. No parallel algorithm or
lower bound is proved.

Proved: skew-symmetric flows vanish on the diagonal
(`flow_self`), total net outflow is zero (`total_eq_zero`), the
value leaving the source equals the value entering the sink
(`value_eq_inflow`), net outflow over a set containing `s` but
not `t` equals the value (`sum_S_eq_value`), weak duality —
every flow value is at most every `s`-`t` cut capacity
(`weak_duality`) and at most the total source capacity
(`value_le_source_cap`); the zero flow is feasible for
nonnegative capacities with value zero (`zero_isFlow`,
`zero_value`); flows add (`add_isFlow`, `value_add`) and scale
by a nonnegative factor (`smul_isFlow`, `value_smul`); residual
capacities are nonnegative (`residual_nonneg`) and the two
directed residuals sum to the two directed capacities
(`residual_pair`); cut capacities are nonnegative for
nonnegative capacities (`cutCap_nonneg`); the work-depth
(Brent) arithmetic shadow (`brent_shadow`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 10 hits, path/repo only (upstream statement path,
dossier/data/atlas and external data mirrors), no `proofs/`
path. Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata. No bodies/code/diffs/handoffs
read, nothing copied, nothing inadvertently seen. Musemath-only
regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] for `scale_window` and exactly
[propext, Classical.choice, Quot.sound] for the other seventeen
printed theorems.
