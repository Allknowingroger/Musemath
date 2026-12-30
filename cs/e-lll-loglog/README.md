# e-lll-loglog — non-progress subcases (entry 487)

Own explicit definitions, explicitly non-progress; a distributed
O(log log n)-round Lovász Local Lemma algorithm is untouched. No
distributed algorithm, round bound, or lower bound is given.

Bad events are finsets of a finite assignment space. Proved:
`sum_badCount` (bad counts sum to total event mass);
`exists_badCount_mul_le` (averaging); `exists_avoid_of_sum_card_lt`
and `exists_avoid_of_card_mul_lt` (counting union bound);
`avoid_mono`; `lll_criterion_half` and `lll_criterion_p_le_half`
(the symmetric criterion `e * p * (d + 1) ≤ 1` forces
`p * (d + 1) ≤ 1 / 2` and `p ≤ 1 / 2`); `union_of_lll` (criterion
implies `m * p < 1` when `m ≤ d + 1`); `log2_log2_pow_pow`,
`log2_log2_mono`, `log2_log2_le_of_le` (the log-log round scale,
with `Nat.log 2`); `main_subcase`.

Side probes (not formalised, lll92_search.py): parallel
Moser–Tardos resampling on random graph colouring (average degree
about 4, 20 colours) took mean 2.83 / 3.22 / 4.58 / 5.40 / 5.98
parallel rounds at n = 50 / 100 / 200 / 400 / 800 (max 12, 60
trials each); average degree about 6, 30 colours: 2.30 / 3.17 /
4.15 / 4.88 / 5.95. Random 5-SAT mean rounds 4.47 / 5.82 / 7.68
at n = 100 / 200 / 400; 4-SAT 2.20 / 3.07 at n = 200 / 400. The
simulation is centralised and the instances random, so no
distributed bound follows. No algorithm and no lower bound found.

Desk outage disclosure: scout batches a and b each stopped after
two unparseable JSONDecodeError deals (4 total, no lease identifier
saved), the stored catalogue was reused, and three explicit-lease
attempts for e-lll-loglog were likewise unparseable, so no working
lease, PLAN/result notes, or release were possible.

Lean/Mathlib 4.33.1 exit 0 (checker-output-cs92.txt), no
sorry/admit/native_decide, no linter warnings final run, axioms
exactly [propext, Classical.choice, Quot.sound] for all twelve
printed theorems. Early runs proof-script errors only (simp loop
in sum_badCount, deprecated push_neg, Nat.log2 lemma names,
cast/commutativity in averaging, omit placement), fixed with no
statement change, those runs' sorryAx not claimed; lake by elan
path. No handoffs/reviews/proof/PR bodies read or used.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID search returned 1 open review issue with the
exact ID in its title — the title, including a short sketch
fragment, was seen, no body read, and nothing from it was used or
copied; all-GitHub exact-ID 0 PRs/issues, exact-title 0,
repositories 0; code search 14 hits path/repo only (upstream
variant statement path statements/e-lll-loglog-c2.lean,
data/cs_lean.json, dossier/atlas/data mirrors, no proofs/ path).
Verdict: crowded at variant/review level upstream, no exact-ID
proof path; Musemath-only regardless, nothing upstream.
