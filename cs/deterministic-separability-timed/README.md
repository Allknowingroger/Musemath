# deterministic-separability-timed — non-progress subcases (entry 521)

Own explicit definitions, explicitly non-progress; whether two timed
languages can be separated by a deterministic timed automaton (and
the decidability of that separability question) is untouched. No
decision procedure, general separator construction, or
undecidability argument is formalised.

Proved: abstract separator algebra (`Separates`, `SeparableBy`);
overlap obstruction (`not_separates_of_mem_inter`); disjoint
languages separated by themselves set-theoretically
(`separates_self_of_disjoint`, `separableBy_univ_of_disjoint`);
complement swaps the languages (`separates_compl`); monotonicity in
both languages and in the separator class (`separates_mono`,
`separableBy_mono_class`); intersection/union of separators
(`separates_inter`, `separates_union`); projection obstruction — a
separator factoring through a map cannot split two words with the
same image (`not_separates_preimage_of_eq`), instantiated for the
untimed projection (`not_separates_untimed_of_eq`); one-clock
threshold separation of finite timestamp sets
(`separates_Iic_of_le_lt`, `lt_of_separates_Iic`,
`exists_separates_Iic_finset`); complete deterministic automaton
runs, append composition, and complementation by swapping final
states (`run_append`, `lang_compl`, `separates_lang_compl`); clock
delay/reset arithmetic and guard behaviour under delay
(`delay_add`, `reset_self`, `delay_reset_self`, `guard_le_of_delay`,
`guard_lt_delay`); monotone timestamps (`monotoneTimes_cons`).
`main_subcase` combines these.

Side probes (not formalised, timed126_search.py): random one-event
timestamp samples threshold-separable 20/2000 at n = 5 and 0/2000 at
n = 10, 20, while threshold-labelled samples always are although
their untimed words coincide; gap-labelled two-event samples always
separated by a gap threshold (1000/1000) and never by an
absolute-time threshold (0/1000); random 6-versus-6 finite languages
over words of length at most 4 separated by a 1/2/3-state DFA in
0/500, 2/500 and 44/500 trials; 44 two-clock regions (max constant
2) on a 0.1 grid. No decision procedure or general separator
construction found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (1 non-matching counted only), all-GitHub exact-ID 0,
exact-title 0, repositories 0 exact (1 non-matching counted only);
code search 8 hits, path/repo only (upstream data path,
dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main by
path metadata; Musemath-only regardless. Nothing upstream.
