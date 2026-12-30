# e-frac-matching-local — non-progress subcases (entry 574)

Own explicit definitions, explicitly non-progress; the posed
question — whether a maximal fractional matching can be computed
in `o(Δ) + O(log* n)` rounds in the LOCAL model (catalogue known:
an `O(Δ)` upper bound, an `Ω(log Δ / log log Δ)` lower bound) —
is untouched. No round-complexity result is proved.

Proved: loads are nonnegative and at most one (`load_nonneg`,
`load_le_one`), total load at most `n` (`sum_load_le`), value at
most `n / 2` and nonnegative (`value_le`, `value_nonneg`); the
saturated vertices of a maximal fractional matching form a vertex
cover (`saturated_vertex_cover`), the unsaturated vertices an
independent set (`unsaturated_independent`), and every neighbour
of an unsaturated vertex is saturated (`neighbour_saturated`);
the value is at least half the number of saturated vertices
(`card_saturated_le`); a maximal fractional matching has at
least half the value of any fractional matching
(`load_le_of_maximal`, `value_le_two_mul_of_maximal`), the
two-approximation shadow; the uniform `1/Δ` weighting is a
fractional matching when degrees are at most `Δ` and adjacency
is symmetric (`uniform_isFracMatching`); the zero matching is
maximal exactly when there are no edges (`zero_isFracMatching`,
`zero_maximal_iff`); scaling down by a factor in `[0, 1]`
preserves fractional matchings (`smul_isFracMatching`); an
integral-valued fractional matching selects at most one edge at
each vertex (`integral_at_most_one`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 11 hits, path/repo only (upstream statement path,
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
