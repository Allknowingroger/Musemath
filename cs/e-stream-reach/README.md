# e-stream-reach — non-progress subcases (entry 494)

Own explicit definitions, explicitly non-progress; polylog-pass
semi-streaming `s`–`t` reachability is untouched. No polylog-pass
algorithm and no super-polylog lower bound is given. Known from the
statement: `n ^ (1/3 + o(1))` passes and an
`Ω(log n / log log n)`-pass lower bound.

Reachability is the reflexive-transitive closure of the edge
relation. Proved: `reach_refl`/`reach_step`/`reach_trans`;
`reach_mono` (adding edges preserves reachability);
`reach_reverse` (reversed graph, reversed reachability);
bounded-step reachability `ReachN` with `reachN_mono` (budget
monotone), `reach_of_reachN`, `exists_reachN_of_reach` (some budget
always suffices) and `reachN_trans` (budgets add under
concatenation — the formal shadow of frontier-expansion passes);
`twoLayer_reach_iff` (in the two-layer graph, `s`–`t` reachability
iff some coordinate is selected by both halves); the one-pass
indexing lower bound `enc_injective`, `card_state_ge` (a summary
from which every coordinate can be recovered takes at least
`2 ^ k` values) and `le_bits_of_card_le` (a `b`-bit one-pass state
forces `k ≤ b`); `main_subcase`.

Side probes (not formalised, stream99_search.py): frontier expansion
on layered graphs needed `layers - 1` passes in reverse stream
order (79 at 80 layers), 1 in forward order, at most 10 in random
order; random DAGs needed mean 2.47–3.10 passes in reverse order
(max 5) and 1.35–1.67 in random order. The indexing family has
exactly `2 ^ k` distinct answer vectors (`k ≤ 10` checked).
Landmark contraction shortened exact distance by a factor of only
about 0.79–0.90 in tested cases. No polylog-pass algorithm and no
lower bound were found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(15 non-matching counted only), code 31 hits path/repo only
(upstream `data/cs_lean.json`, dossier/atlas/data mirrors and
unrelated repositories), no `proofs/` path; non-duplicate, not
crowded by exact search. Nothing upstream.
