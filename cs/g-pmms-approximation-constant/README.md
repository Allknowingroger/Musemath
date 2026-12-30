# g-pmms-approximation-constant — non-progress subcases (entry 536)

Own explicit definitions, explicitly non-progress; the best
approximation factor for pairwise maximin share (PMMS) allocations
is untouched (catalogue known: `4 / 5 ≤ α ≤ (√79 - 5) / 4 ≈
0.97205`). No allocation algorithm and no approximation factor is
proved.

Proved, with additive bundle value as a finset sum and the
two-agent maximin value of a bundle `S` defined as the maximum
over subsets `T ⊆ S` of `min (value T) (value (S \ T))`:
bundle-value nonnegativity, monotonicity and disjoint additivity
(`value_nonneg`, `value_mono`, `value_union_disjoint`,
`value_add_sdiff`); the two-agent maximin value is attained by
some split (`exists_attains`) and is at least each split's minimum
(`le_twoMMS`); it is nonnegative for nonnegative valuations
(`twoMMS_nonneg`) and at most half the bundle total
(`two_mul_twoMMS_le`, `twoMMS_le_value`); an attaining split gives
both sides at least the maximin value — the exact two-agent case
(`exists_split_ge`); a singleton bundle has maximin value zero
(`twoMMS_singleton`); holding at least half of a pair's total
value implies the exact pairwise bound for that pair
(`exact_of_half_le`); approximation monotonicity in the factor
(`approx_mono`, `approx_zero`); catalogue-window arithmetic
(`constants_window`, `constants_gap`). `main_subcase` combines
these.

Side probes (not formalised, pmms141_search.py): exact best
achievable ratio over all allocations under the own pairwise
definition above, random valuations — mean best ratio
1.2838/1.2834 for 2 agents with 6/8 items, 1.1998/1.1218 for
3 agents with 6/7 items, minima at least 1.0000 in these small
random trials; identical valuations gave ratio exactly 1.0000.
Disclosure: a first uncached probe run was too slow and was
killed, replaced by the bounded cached version above. No
allocation rule approaching the catalogue window and no
worst-case family found; small random instances do not exhibit
the worst case.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 1 open review issue whose title claims a new bound —
title only seen, disclosed, no body read, nothing used;
all-GitHub exact-ID 0, exact-title phrase 0, repositories 0;
code 10 hits path/repo only (upstream statement path,
dossier/data/atlas mirrors), no `proofs/` path. Review-crowded
at exact-ID level, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
