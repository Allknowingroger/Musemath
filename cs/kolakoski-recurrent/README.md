# kolakoski-recurrent — non-progress subcases (entry 525)

Own explicit definitions, explicitly non-progress; whether every
block of the Kolakoski sequence comes back is untouched. No
recurrence proof and no non-recurring block is formalised.

Proved: the complement letter `3 - x` swaps `1` and `2`
(`compl_letter`, `compl_compl`, `compl_ne_self`); runs of length
at most two — no three consecutive equal terms
(`not_three_equal`) and a repeated pair forces the complement
next (`next_eq_compl_of_eq`); block occurrence basics
(`occursAt_zero_length`, `occurs_of_occursAt`, `occursAt_prefix`,
`occursAt_shift`, `occurs_tail_of_occursAt`); recurrence basics —
an occurrence beyond any bound and after any given occurrence
(`exists_occurrence_gt`, `recurrent_occurs`, `recurrent_prefix`);
letters of an occurring block are letters
(`letter_of_occursAt`); a binary encoding bound below `2^L`
(`encode_lt_pow_two`); run-expansion length bounds between the
number of runs and twice it (`expand_length_bounds`); alternating
run letters have period two (`run_letter_period_two`).
`main_subcase` combines these.

Side probes (not formalised, kolakoski130_search.py): first
200000 terms generated, run-length self-description verified on
a prefix, frequencies of `1`/`2` 0.50005/0.49995; distinct blocks
of lengths 2, 3, 4, 5, 6, 8, 10, 12 numbered 4, 6, 10, 14, 18,
34, 50, 78 with maximum recurrence gaps 9, 10, 40, 41, 43, 180,
180, 1060 and no singletons; every block of length up to 14 in
the first half recurred in the second half. No recurrence proof
and no non-recurring block found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories 0;
code 10 hits path/repo only (upstream reductions path,
dossier/data/atlas mirrors), no `proofs/` path. Non-duplicate,
not crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
