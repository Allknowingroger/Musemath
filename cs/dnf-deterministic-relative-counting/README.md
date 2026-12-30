# dnf-deterministic-relative-counting — non-progress subcases (entry 488)

Own explicit definitions, explicitly non-progress; a deterministic
FPTAS for counting DNF solutions with relative error is untouched.
No deterministic approximation algorithm, running-time bound, or
lower bound is given.

A DNF formula is a finite family of terms, each identified with its
finset of satisfying assignments; the count is the cardinality of
the union. Proved: `count_le_sum` (union bound);
`le_count_of_mem` (single-term lower bound); `count_mono`;
`count_insert_le`; `count_pair` (exact two-term
inclusion–exclusion); `count_eq_sum_of_disjoint` (union bound exact
for pairwise disjoint terms); `sum_cover` (coverage identity behind
Karp–Luby: coverage summed over all assignments equals the sum of
term counts); `mem_satSet_iff_cover_pos`; `card_term` (a term
fixing values on a set `s` of variables of an `n`-variable formula
has exactly `2 ^ (n - s.card)` satisfying assignments);
`relApprox_self`, `relApprox_mono`, `eq_zero_of_relApprox_zero`
(an estimate of 0 at relative error `< 1` forces a zero count —
the rare-event obstruction); `main_subcase`.

Side probes (not formalised, dnf93_search.py): exact counts and
Karp–Luby relative variance on random DNF formulae — mean relative
variance 0.230 / 0.339 / 0.314 / 0.348 / 0.353 (max 0.436) at
n = 12 / 14 / 16 / 18 / 20, m = 10 / 20 / 30 / 50 / 80 terms of
width 3 / 3 / 4 / 4 / 5, union-bound ratio S/|U| mean
1.705–3.256. Truncated inclusion–exclusion (Bonferroni) mean
relative error at order 4 still 0.332 (n = 14, m = 20, width 3)
and 0.130 (n = 16, m = 30, width 4). Rare-event regime:
union-bound satisfying density 9.54e-5 at n = 30, m = 100,
width 20. A first pure-Python search run was killed as too slow
and replaced by a vectorised one. No deterministic scheme and no
lower bound found.

Desk outage disclosure: scout batch a stopped after two
unparseable JSONDecodeError deals and one wait-and-retry deal was
likewise unparseable (3 total, no lease identifier saved), so the
stored catalogue was reused and no working lease, PLAN/result
notes, or release were possible.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs93.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all thirteen
printed theorems. Early runs proof-script errors only (unknown
biUnion subset lemma name, PairwiseDisjoint form, sum_comm form,
equiv field syntax, unused section variables, mul_lt_mul form),
fixed with no statement change, those runs' sorryAx not claimed;
lake by elan path. No handoffs/reviews/proof/PR bodies read or
used, nothing inadvertently seen.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0 PRs/issues, all-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 10 hits path/repo only
(upstream statement path
statements/dnf-deterministic-relative-counting.lean,
data/cs_lean.json, dossier/data/atlas mirrors, no proofs/ path).
Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata; Musemath-only regardless, nothing upstream.
