# co-context-free-period-growth — non-progress subcases (entry 512)

Own explicit definitions, explicitly non-progress; how large finite
orders can get in a co-context-free group is untouched (catalogue
known: `exp(C n^4)` upper bound, `exp(C n^2)` reached by Thompson's
group `V`). No co-context-free group, word length, or period-growth
bound is formalised.

Proved: order is invariant under inverse (`orderOf_inv_eq`) and
conjugation (`orderOf_conj_eq`); `orderOf (x^n)` divides
`orderOf x` (`orderOf_pow_dvd'`); powers below the order are
distinct, so there are exactly `orderOf x` of them
(`pow_injOn_range`, `card_powers`); commuting periods combine
through the lcm (`orderOf_mul_dvd_lcm'`, `orderOf_mul_le_lcm`) and
multiply when coprime (`orderOf_mul_eq_mul_of_coprime`); a uniform
period bound `B` gives exponent `B !`
(`pow_factorial_eq_one_of_periodBound`); in a finite group
`orderOf x ≤ |G|`, `orderOf x ∣ |G|` and `x ^ |G| = 1`
(`orderOf_le_card`, `orderOf_dvd_card'`, `pow_card_eq_one`).
`main_subcase` combines these.

Side probes (not formalised, period117_search.py): exact Landau
values by prime-power DP give `log g(n) / sqrt(n log n)` rising from
0.632 at n = 5 to 1.002 at n = 1000; on quadratic support
`N = n^2`, `log g(N) / n` is only 1.428–2.604 for n = 5–30, so
permutation cycle structure on polynomial support yields at most
`exp(O(n sqrt(log n)))`, far below the `exp(C n^2)` scale.
`log lcm(1..n) / n` is 0.94–1.03 for n = 50–1000; random
permutations have mean log order 3.593/5.926/8.105/10.524 at
n = 20/50/100/200, well below the Landau maxima. No upper bound and
no construction found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 10
hits path/repo only (dossier/data/atlas mirrors and own Musemath
mention), no `proofs/` path (no bodies read, nothing used or
copied). Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata; Musemath-only regardless. Nothing
upstream.
