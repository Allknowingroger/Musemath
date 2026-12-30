# e-set-agreement-registers — non-progress subcases (entry 508)

Own explicit definitions, explicitly non-progress; whether every
deterministic obstruction-free one-shot `k`-set-agreement protocol
for `n` processes needs at least `n - k + 1` read/write registers
is untouched. No protocol lower bound beyond elementary counting
is proved.

Proved: decision values contained in a finite set have
cardinality at most that set's (`card_decisions_le`); with at most
`k < n` decision values two processes collide
(`exists_collision`); constant decisions give one value
(`card_eq_one_of_const`); identity (solo) decisions give `n`
values (`card_id_decisions`), so solo-validity plus `k`-agreement
forces `n ≤ k` in that extreme (`le_of_solo`); first writes to
`m` registers have a register first-written by a fibre with
`n ≤ m * fibre` (`exists_fibre`); bound arithmetic at `k = 1`,
`k = n - 1`, `k = n`, and `k * ⌊(n-1)/k⌋ ≤ n - 1`
(`lower_mul_le`). `main_subcase` combines these.

Side probes (not formalised, setagree113_search.py): known bound
gap `⌊(n-1)/k⌋ + 1` to `n - k + 1` tabulated for `n ≤ 12`
(e.g. `n = 12, k = 2`: 6 to 11; bounds meet only at `k = 1` and
`k = n - 1`). A toy one-write-then-read protocol enumerated over
all schedules for `n ≤ 5` and sampled for larger `n` always
allows `n` distinct decisions (solo executions), far from
`k`-set agreement for `k < n` at any register count. No tight
lower-bound argument and no protocol using fewer than
`n - k + 1` registers found. Disclosure: a first enumeration run
including `n = 6` was killed as too slow and replaced bounded.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0 exact (5 non-matching counted only), code 8 hits path/repo
only (dossier/data/atlas mirrors), no `proofs/` path (no bodies
read, nothing used or copied). Verdict: non-duplicate, not
crowded by exact search, no proof on main by path metadata;
Musemath-only regardless. Nothing upstream.
