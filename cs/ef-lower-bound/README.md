# ef-lower-bound — non-progress subcases (entry 589)

Own explicit definitions, explicitly non-progress; the posed
question — superpolynomial lower bounds for Extended Frege
(catalogue known: open; no superpolynomial lower bound even for
Frege) — is untouched. No proof-size lower bound is proved.

Proved: formula size positivity and subformula size bounds
(`size_pos`, `size_le_conj_left`, `size_le_imp_right`); basic
tautologies (`taut_imp_self`, `taut_em`, `taut_double_neg`,
`taut_contrapositive`, `taut_and_intro`, `taut_de_morgan`);
modus ponens soundness (`mp_sound`) and soundness of a toy
Frege-style derivability with two axiom schemas (`provable_sound`);
substitution evaluation (`eval_subst`), substitution preserving
tautologies (`taut_subst`, the extension-variable shadow) and a
quadratic substitution size bound (`size_subst_le`); resolution
soundness for clauses as finite sets of literals
(`resolvent_sound`); the pigeonhole shadow, no injection from
`n + 1` pigeons into `n` holes (`no_inj_succ`); valuation
counting `2 ^ n` (`card_valuations`); scale arithmetic
(`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 0 hits. Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read,
nothing copied, nothing inadvertently seen. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext] or exactly [propext, Classical.choice,
Quot.sound] for the thirteen printed theorems.
