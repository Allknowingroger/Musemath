# tau-conjecture — non-progress subcases (entry 568)

Own explicit definitions, explicitly non-progress; the posed
question — the Shub–Smale τ-conjecture, that the number of
distinct integer roots of a univariate integer polynomial computed
by a straight-line programme of length τ is polynomially bounded
in τ (catalogue known: open; implies VP≠VNP-type and P_C≠NP_C
separations, Bürgisser) — is untouched. No polynomial root bound
is proved; only the trivial exponential one.

Proved: distinct integer roots are bounded by the degree
(`card_intRoots_le_natDegree`); a gate-degree sequence starting at
most 1 and at most doubling per gate stays below `2 ^ i`
(`gate_degree_le`), so degree obeying the gate bound for τ gates
gives at most `2 ^ τ` integer roots (`card_intRoots_le_two_pow`) —
the exponential bound the conjecture asks to improve to
polynomial; the product of distinct linear factors has exactly
the prescribed integer roots (`intRoots_prod_linear`,
`card_intRoots_prod_linear`); repeated squaring `X ^ (2 ^ k) - 1`
has degree `2 ^ k` (`natDegree_pow_two_sub_one`) but exactly two
integer roots `{1, -1}` (`intRoots_pow_two_sub_one`,
`card_intRoots_pow_two_sub_one`), so degree alone cannot force
many integer roots; composition multiplies degrees
(`natDegree_comp_mul`), the mechanism reaching exponential degree
from short programmes; nonzero constants have no integer roots
(`intRoots_C`) and nonzero constant scaling does not change them
(`intRoots_C_mul`); scale arithmetic (`scale_window`:
`(τ + 1) ^ c ≤ 2 ^ (τ * c)`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (17 non-matching tokenised results counted only),
all-GitHub exact-ID 0, exact-title 0, repositories 13 with one
exact-name-containing repository
(`vibemathing/problem-um-opg-696-ding-s-tau-r-vs-tau-conjecture-77524412`,
name only seen); code search 190 hits, first 100 path/repo only,
including upstream `reductions/tau-conjecture.R1.lean`, dossier
mirrors and many external τ-conjecture repositories/paths; a
targeted upstream code search found no `proofs/` path, only the
reductions path. Verdict: crowded externally at path/repository
level, no exact-ID issue and no proof on upstream main by path
metadata. No bodies/code/diffs/handoffs read, nothing copied or
used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext] for `gate_degree_le`, exactly
[propext, Classical.choice, Quot.sound] for the other twelve
printed theorems.
