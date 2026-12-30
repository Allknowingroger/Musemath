# santa-claus-config-lp-gap — non-progress subcases (entry 556)

Own explicit definitions, explicitly non-progress; the posed
question — the integrality gap of the configuration LP for
restricted Santa Claus, catalogue known between `2` and `13 / 4`
— is untouched. No improved upper bound and no gap example is
given.

Proved: bundle values of an allocation are nonnegative
(`bundle_nonneg`), each at most the total item size
(`bundle_le_total`), and their sum at most the total
(`sum_bundle_le_total`), so a common lower bound `T` on every
bundle forces `m * T ≤ total`
(`card_mul_le_total_of_forall_le`) and some agent is at most the
average (`exists_bundle_le_average`); scaling all sizes scales
bundles (`bundle_smul`) and pointwise larger sizes give larger
bundles (`bundle_mono`); a bundle respecting eligibility is a
sum over eligible items only (`bundle_eq_sum_eligible`); the
LP-side averaging shadow — a fractional configuration solution
with agent weights summing to one, item capacities at most one
and every used configuration worth at least `T` also forces
`m * T ≤ total` (`lp_card_mul_le_total`); catalogue window
arithmetic (`constants_window`, `gap_le_of_mem`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories 0;
code search 13 hits, path/repo only, including variant proof
paths `proofs/santa-claus-config-lp-gap.R1.H2.R1.H1.lean` and
`proofs/santa-claus-config-lp-gap.R1.H2.R1.H2.R1.H1.lean`, a
statement path and a reductions path on upstream main, plus
dossier/data/atlas mirrors. Verdict: variant-crowded at variant
level, no exact-ID proof path. No bodies/code/diffs/handoffs
read, nothing copied or used. Musemath-only regardless. Nothing
upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all twelve printed theorems.
