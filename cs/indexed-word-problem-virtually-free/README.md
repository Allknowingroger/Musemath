# indexed-word-problem-virtually-free — non-progress subcases (entry 584)

Own explicit definitions, explicitly non-progress; the posed
question — whether every group whose word problem is an indexed
language is virtually free (catalogue known: true for
context-free languages by Muller and Schupp; no other group with
indexed word problem is known) — is untouched. No indexed
grammar, characterisation or counterexample is proved.

Proved: empty and singleton word-problem membership
(`nil_mem`, `singleton_mem_iff`); closure under concatenation
(`append_mem`), inverse-reversal (`prod_map_inv_reverse`,
`inv_reverse_mem`), conjugation (`conjugate_mem`) and powers
(`replicate_mem`); homomorphism image and injective pullback
(`prod_map_hom`, `map_mem_of_mem`,
`mem_of_map_mem_of_injective`); subgroup word problem iff image
word problem (`subgroup_mem_iff`); commutative permutation
invariance and commutator triviality (`perm_mem_of_comm`,
`commutator_mem_of_comm`); finite-group prefix pigeonhole
(`exists_prefix_collision`); words of length `n` over `k`
letters number `k ^ n` (`card_words`); length shadows and scale
arithmetic (`length_inv_reverse`, `length_append`,
`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 9 hits, path/repo only (dossier/data/atlas
mirrors), no `proofs/` path. Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata. No
bodies/code/diffs/handoffs read, nothing copied, nothing
inadvertently seen. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] or exactly [propext, Classical.choice, Quot.sound] for
the nineteen printed theorems.
