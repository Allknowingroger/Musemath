# space-needle-power-of-two — non-progress subcases (entry 590)

Own explicit definitions, explicitly non-progress; the posed
question — whether the catalogue's one-line sequence ever hits a
power of two (catalogue known: undecided; expected no; first 100
million terms checked) — is untouched. The shadow step studied
here, `x ↦ x + oddPart x`, is not claimed to be that sequence.

Proved: odd part positive, odd, dividing and at most `n`
(`oddPart_pos`, `odd_oddPart`, `oddPart_dvd`, `oddPart_le`); odd
numbers are their own odd part (`oddPart_eq_self_of_odd`);
doubling preserves the odd part (`oddPart_two_mul`); odd part
multiplicative (`oddPart_mul`); `n = 2^k * oddPart n` for some `k`
(`exists_pow_mul_oddPart`); odd part one iff a power of two
(`oddPart_eq_one_iff`); the shadow step strictly increases
(`step_gt`); the odd part divides the odd part after one step and
after any number of steps (`oddPart_dvd_oddPart_step`,
`oddPart_dvd_oddPart_iterate`); hence a shadow sequence starting
with odd part above one never hits a power of two
(`iterate_ne_pow_two`), in particular from 3 and from 100
(`main_subcase`); iterates grow at least linearly
(`iterate_ge_add`); odd part of `2^k * m` for odd `m` is `m`
(`oddPart_pow_two_mul_odd`); scale arithmetic (`scale_window`).

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 0 hits. Verdict: non-duplicate, not crowded by
exact search, no proof on main by path metadata;
Musemath-only regardless. No bodies/code/diffs/handoffs read,
nothing copied, nothing inadvertently seen. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext, Quot.sound] for `scale_window` and exactly [propext,
Classical.choice, Quot.sound] for the other twelve printed
theorems.
