# lehnert-conjecture — non-progress subcases (entry 551)

Own explicit definitions, explicitly non-progress; Lehnert's
conjecture — every co-context-free group embeds in Thompson's
group `V` — is untouched. No embedding proof and no
obstruction is given. Catalogue known: every finitely
generated subgroup of `V` is co-context-free.

Proved: word evaluation composes over concatenation
(`evalWord_append`) and is preserved by homomorphisms
(`evalWord_map`); an injective homomorphism reflects identity
and non-identity of word values, so the non-identity word
language pulls back exactly along an embedding
(`mem_nonIdWords_map_iff`, `evalWord_map_eq_one_iff`); every
group embeds in its permutation group (`cayley_injective`,
`exists_embedding_perm`), the finite leaf-permutation
subgroups of `V` in the finite case; a finite-state run whose
state is the current product recognises non-identity words
(`run_append`, `run_one_eq_evalWord`,
`mem_nonIdWords_iff_run_ne_one`); dyadic leaves at depth `k`
number `2 ^ k` and their permutations `Nat.factorial (2 ^ k)`
(`card_dyadicLeaf`, `card_perm_dyadicLeaf`); permutations
have finite order (`perm_pow_card_eq_one`,
`exists_pos_pow_perm_eq_one`); `main_subcase`.

GitHub all-search exact ID/title metadata only:
non-duplicate, not crowded by exact search — all-GitHub
exact-ID 0, exact-title 0, repositories 0, code 38 hits
path/repo only (dossier/data/atlas mirrors and an unrelated
research repository's note paths), no `proofs/` path, no
proof on main by path metadata. No bodies read, nothing
copied. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, axioms standard subsets as
printed in the Lean file.
