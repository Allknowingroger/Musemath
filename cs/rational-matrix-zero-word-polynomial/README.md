# rational-matrix-zero-word-polynomial — non-progress subcases (entry 569)

Own explicit definitions, explicitly non-progress; the posed
question — how many factors from a finite set of rational `d x d`
matrices can be needed to reach the zero matrix, when some product
is zero (catalogue known: at most
`exp (O (sqrt d * log (2d)^2))` factors are enough; about
`d^3 / 216` can be needed, families in dimension `6m` with two
matrices) — is untouched. No polynomial upper bound is proved.

Proved: word products concatenate (`wordProd_append`) and a
repeated factor is a power (`wordProd_replicate`); a zero factor
anywhere kills the word (`wordProd_eq_zero_of_mem`), and extending
a zero word stays zero; the determinant of a word is the product
of the determinants (`det_wordProd`), so a zero word in positive
dimension has a singular factor
(`exists_det_eq_zero_of_wordProd_eq_zero`) and a word of invertible
factors is never zero (`wordProd_ne_zero_of_forall_det_ne_zero`);
scaling every factor by `c` scales the word by `c ^ length`
(`wordProd_map_smul`); if `A * B = 0` then `A` kills the range of
`B` (`mulVec_eq_zero_of_mul_eq_zero`); a product of `n` strictly
upper triangular factors vanishes `n` steps above the diagonal
(`wordProd_apply_eq_zero_of_strictUpper`), so any `d` such factors
multiply to zero (`wordProd_eq_zero_of_strictUpper`); the shift
matrix satisfies `shift ^ d = 0` (`shift_pow_eq_zero`) but
`shift ^ k ≠ 0` for `k < d` (`shift_pow_ne_zero`, via the
`(0, k)` entry being one), so `d` is sharp for that family;
scale arithmetic (`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0 exact (9 non-matching tokenised results counted only),
all-GitHub exact-ID 0, exact-title 0, repositories 0; code search
15 hits, path/repo only, including a variant proof path
`proofs/rational-matrix-zero-word-polynomial.R1.H2.R1.H2.lean`
and reduction paths on upstream main, plus dossier/data/atlas
mirrors. Verdict: variant-crowded at variant level, no exact-ID
proof path. No bodies/code/diffs/handoffs read, nothing copied or
used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all fourteen
printed theorems.
