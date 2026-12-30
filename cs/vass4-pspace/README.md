# vass4-pspace — non-progress subcases (entry 571)

Own explicit definitions, explicitly non-progress; the posed
question — whether reachability in a vector addition system with
states and four counters is in polynomial space (catalogue known:
between PSPACE-hard and EXPSPACE, shortest runs can have doubly
exponential length) — is untouched. No polynomial-space algorithm
and no lower bound is proved.

Proved: reachability is a preorder and step-counted reachability
composes (`reach_trans`, `reach_of_reachN`, `reachN_add`);
monotonicity — a run replays from any shifted-up start, ending
shifted up by the same amount (`step_shift`, `reach_shift`,
`reachN_shift`), with the coverability shadow
(`exists_cover_of_reach`); counter totals (`total_shift`,
`counter_le_of_step`, `total_le_of_step`, `total_lt_of_step`) and
runs of a strictly decreasing system bounded by the initial total
(`reachN_length_le_total`); weighted invariants preserved by every
run (`weighted_invariant`); parity shadow for even updates
(`even_sub_of_reach`); boxed configurations counted exactly,
`q * (B + 1) ^ d` in dimension `d` and `q * (B + 1) ^ 4` for four
counters (`card_box`, `card_box_four`, `mem_box`); naming
arithmetic `(2 ^ k) ^ 4 = 2 ^ (4 * k)` (`scale_window`,
`box_le_pow`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream exact-ID
0, all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 11 hits, path/repo only (upstream statement path,
dossier/data/atlas mirrors, an own Musemath mention), no `proofs/`
path. Verdict: non-duplicate, not crowded by exact search, no
proof on main by path metadata. No bodies/code/diffs/handoffs read,
nothing copied or used. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run, axioms
[propext], [propext, Quot.sound] or exactly
[propext, Classical.choice, Quot.sound] for the twenty printed
theorems.
