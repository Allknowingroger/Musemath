# g-pac-learn-dfa-uniform — non-progress subcases (entry 495)

Own explicit definitions, explicitly non-progress; PAC learning of
finite automata under the uniform distribution is untouched. No
learning algorithm, uniform-distribution sample-complexity bound, or
hardness result is given.

A DFA with `n` states over a finite alphabet `σ` is a start state, a
transition function and an accept predicate; running a word is a
left fold. Proved: `runFrom_append`/`run_append` (running a
concatenation splits); state equivalence is reflexive, symmetric and
transitive (`stateEquiv_refl`/`_symm`/`_trans`), implies equal
acceptance (`accept_eq_of_stateEquiv`), is preserved by transitions
(`stateEquiv_step`), and inequivalence is witnessed by a
distinguishing continuation (`not_stateEquiv_iff`);
`accepts_append_eq_of_run_eq` (strings reaching the same state agree
on every continuation); `card_le_of_pairwise_distinguished`
(pairwise continuation-distinguished strings number at most `n` —
the Myhill–Nerode shadow); `card_dfa` (exactly
`n * n ^ (n * |σ|) * 2 ^ n` DFAs); `card_labellings_le` (at most that
many labellings realised on any examples);
`exists_unrealisable_labelling` (once `2 ^ m` exceeds the class size
some labelling of `m` examples is unrealisable);
`exists_shortest_distinguishing`; `main_subcase`.

Side probes (not formalised, pacdfa100_search.py): naive RPNI-style
greedy state merging from uniform random examples (length ≤ 10,
10 trials) generalised poorly — mean test error 0.296/0.220/0.181
at m = 50/100/200 for 4-state targets and 0.278/0.233/0.189 for
6-state targets, with hypotheses of 58–140 states. A first larger
run timed out at 240 s with no output and was replaced by this
bounded version. Finite-class counting: log|H| = 4.2/13.9/38.8/
99.8/244.0 at n = 2/4/8/16/32 binary states, giving
(ε = δ = 0.05) sample bounds 143/337/836/2056/4940. Exact
enumeration: 64 two-state binary DFA structures realise 26 distinct
labellings on strings of length ≤ 4. No polynomial-time PAC learner
and no hardness gap were found.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0, code 8
hits path/repo only (upstream `data/cs_lean.json`, data/atlas
mirrors), no `proofs/` path; non-duplicate, not crowded by exact
search. Nothing upstream.
