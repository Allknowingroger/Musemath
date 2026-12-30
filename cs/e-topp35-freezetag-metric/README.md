# e-topp35-freezetag-metric — non-progress subcases (entry 579)

Own explicit definitions, explicitly non-progress; the posed
question — an `o(log n)` approximation for freeze-tag in general
metrics (catalogue known: `O(log n)` greedy in any metric, `5/3`
inapproximability, `O(1)` in Euclidean/geometric settings) — is
untouched. No approximation algorithm, ratio bound or lower bound
is proved.

Proved: in a wake-time relaxation (parent chains to the source,
wake times respecting travel distances) every wake time is at
least the distance from the source (`dist_le_wake`), a farthest
robot exists (`exists_farthest`), makespan at least the radius
(`dist_le_of_wake_le`) and at least half the diameter
(`dist_le_add_wake`); a sequential parent chain wakes everyone
within `(n - 1) * D` when all mutual distances are at most `D`
(`exists_sequential`); awake count at most doubles per round
when newly woken robots have distinct previously awake wakers
(`card_awake_le_two_pow`), so waking all `n` robots needs rounds
`k` with `n ≤ 2 ^ k` (`n_le_two_pow_of_awake`); a nearest asleep
robot exists (`exists_nearest`); scaling a line instance scales
distances (`dist_smul_line`); approximation ratios chain
(`approx_chain`); scale arithmetic (`scale_window`);
`main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 1 open review issue whose title claims the `o(log n)`
target is already an `O(√log n)` approximation from 2003 —
title only seen, disclosed, no body read, nothing used;
all-GitHub exact-ID 0, exact-title 0, repositories 0; code
search 12 hits, path/repo only (dossier/data/atlas mirrors), no
`proofs/` path. Verdict: review-crowded at exact-ID level, no
proof on main by path metadata. A first exact-title query with
the full punctuated title failed validation (422) and was rerun
with an unpunctuated title. No bodies/code/diffs/handoffs read,
nothing copied. Musemath-only regardless. Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for the
twelve printed theorems.
