# monotone-influence-vs-sensitivity — non-progress subcases (entry 585)

Own explicit definitions, explicitly non-progress; the posed
Servedio–Tan question — whether total influence of a monotone
Boolean function is at most a fixed power of its sensitivity
(catalogue known: upper bound `ln 2 * s(f) * (1+o(1))`,
constructions with influence `Omega(s^0.61)`) — is untouched.
No power bound, construction or lower bound is proved.

Proved: flip involution and coordinate values (`flip_flip`,
`flip_apply_self`, `flip_apply_ne`); sensitivity at most `n`
(`sensAt_le`) and influence count at most `2 ^ n`
(`inflCount_le`); sum of sensitivities equals sum of influence
counts (`sum_sensAt_eq_sum_inflCount`); total influence
nonnegative and at most any uniform sensitivity bound, hence at
most `n` (`totalInfluence_nonneg`,
`totalInfluence_le_of_sens_le`, `totalInfluence_le_n`) — the
trivial linear bound only; monotone sensitive coordinates cross
false-to-true upward and true-to-false downward
(`monotone_sensitive_up`, `monotone_sensitive_down`); constants
have sensitivity and influence zero (`monotone_const`,
`sensAt_const`, `totalInfluence_const`); dictators are monotone
with sensitivity and total influence one (`monotone_dictator`,
`sensAt_dictator`, `totalInfluence_dictator`); majority of three
is monotone, has sensitivity at most two everywhere and total
influence `3 / 2` (`monotone_maj3`, `sensAt_maj3_le`,
`totalInfluence_maj3`, the last two by `decide +kernel`,
disclosed); scale arithmetic (`scale_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0 (first
punctuated title query failed validation, rerun unpunctuated),
repositories 0; code search 12 hits, path/repo only, including
variant proof path
`proofs/monotone-influence-vs-sensitivity.R1.H1.lean` and a
reductions path on upstream main, plus dossier/data/atlas
mirrors. Verdict: variant-crowded at variant level, no exact-ID
proof path; Musemath-only regardless. No bodies/code/diffs/
handoffs read, nothing copied, nothing inadvertently seen.
Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
none, [propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the eighteen printed
theorems.
