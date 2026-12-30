# anti-recurrence-automatic — non-progress subcases (entry 534)

Own explicit definitions, explicitly non-progress; Clergyman's
conjecture (anti-recurrence numbers come from an automaton) is
untouched (catalogue known: true under a condition on `c`; proved
for `(1,1)`, `(1,1,1)`, `(1,1,1,1)`, `(1,2)`, `(2,1)`). No
complementary pair is constructed, no existence or uniqueness is
proved, and no automaton for the discrepancy is produced.

Proved, in zero-based shadow form with trace `τ = ∑ j, a j`, slope
`κ = k * τ + 1` and term `∑ j, a j * B (k * n + j)`: positive
coefficients force `k ≤ τ` (`le_trace`); slope arithmetic
(`slope_gt`, `trace_lt_slope`); a strictly monotone sequence grows
at least by its index (`le_of_strictMono`); term bounds from
two-sided bounds on `B` (`term_ge`, `term_le`); the resulting
discrepancy window against the linear progression `κ * (n + 1)`
(`term_le_slope_add`, `slope_le_term_add`); the term sequence is
strictly increasing when `B` is strictly monotone and coefficients
are positive (`term_lt_succ`); complement counting below `N`
(`card_add_card_of_compl`); a bounded discrepancy takes finitely
many values (`finite_range_of_bounded`); pattern counting
`m ^ L` (`card_patterns`); base-`τ` block growth
(`lt_pow_of_two_le`); first terms `3, 9, 13` for `(1,1)`
(`example_one_one`, by `decide +kernel`, disclosed).
`main_subcase` combines these.

Side probes (not formalised, antirec139_search.py): prefixes
constructed by scanning for `(1,1)`, `(1,2)`, `(2,1)`, `(1,1,1)`,
`(2,3)`, `(3,1,2)` (3000 terms each, recurrence and partition
checked on the prefix); discrepancy `A_n - κn` stayed in a small
range (e.g. `-2..-1` for `(1,1)`, `-7..0` for `(2,3)`), and
distinct `τ`-kernel patterns of length at most 200 numbered
9–76 at the tested depths. No automaton construction and no
counterexample found. Disclosure: a web search for the definition
returned pages claiming the full conjecture proved, with a
mechanism sketch in the snippets; that material was not used or
copied, and the subcases above are elementary and independent.

GitHub all-search exact ID/title, metadata only: upstream exact-ID
1 open review issue whose title claims the full conjecture proved
(title only seen, disclosed, no body read, nothing used),
all-GitHub exact-ID 0, exact-title 0, repositories 0 exact
(2 non-matching counted only); code 10 hits path/repo only
(dossier/data/atlas mirrors and own Musemath mention), no
`proofs/` path. Review-crowded at exact-ID level, no proof on
main by path metadata; Musemath-only regardless. Nothing
upstream.
