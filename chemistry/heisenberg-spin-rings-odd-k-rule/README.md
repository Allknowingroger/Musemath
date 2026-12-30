# heisenberg-spin-rings-odd-k-rule — non-progress subcases (entry 591)

Left to Solve chemistry iteration 1. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed odd-`k` rule for ground
states of Heisenberg spin rings, which is untouched.

Desk outage (503/unparseable deals, batches a and b) meant no working
lease, PLAN/result notes, or release were possible; the problem was
chosen from upstream statement-path metadata only. GitHub search of all
of GitHub, exact ID/title, metadata only: upstream exact-ID 0 exact
(1 non-matching counted only), all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 12 hits, path/repo only (upstream statement
path, dossier/data/atlas mirrors), no `proofs/` path. Verdict:
non-duplicate, not crowded by exact search, no proof on main by path
metadata. No bodies/code/diffs/handoffs read or used. Disclosure: one
early code-search probe printed a truncated `import ...` fragment from
an upstream library file before the extractor was fixed; not read for
content, not used. A later candidate's issue search hit a GitHub 403
rate limit and that search scope was stopped; the chosen problem's
search had already completed before the limit.

Deep search (exact diagonalisation, `heisenberg1_search.py`): ground
energies/degeneracies for rings n=3..12 — even n unique Sz=0 ground
state, odd n fourfold (Sz=±1/2, two momenta); ground translation
k-indices n=4:0, 6:3, 8:0, 10:5 (units 2π/n), odd n=5:{1,4},
7:{2,5}, 9:{2,7}. No proof of the rule found.

Proved in `HeisenbergRingSubcases.lean`: magnetisation bound and
parity (`sz2 ≡ n mod 2`, so odd rings never have `sz2 = 0`), pair-flip
magnetisation preservation, bond-diagonal energies ±1/4, ferromagnetic
diagonal energy n/4 and diagonal bound, exact two-spin singlet
(-3/4) and triplet (1/4) eigenvalues with orthogonality/norm,
momentum-index parity arithmetic, scale arithmetic, `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem1.txt`), no sorry/admit/native_decide
(`decide +kernel` disclosed for two finite sums), no linter warnings
final run, axioms exactly [propext, Classical.choice, Quot.sound] for
thirteen printed theorems, [propext, Quot.sound] for
momentum_index_parity, [propext] for scale_window. Early runs
proof-script errors only, fixed with no statement weakening, those
runs' sorryAx not claimed.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
