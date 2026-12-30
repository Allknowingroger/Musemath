# even-heisenberg-spin-rings-first-excited-triplet — non-progress subcases (entry 601)

Left to Solve chemistry iteration 11. Explicitly **non-progress**:
own explicit definitions, not claimed as the posed problem (whether
the first excited state of every even antiferromagnetic Heisenberg
spin ring is a single triplet; catalogue known: the ground state is
a nondegenerate singlet, and the lowest level of spin 1 is a single
triplet below all levels of spin 2 or more, by Lieb--Mattis;
diagonalisation finds the triplet as first excited level for small
even rings), which is untouched.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1--10 done/dropped
problems.

GitHub search of all of GitHub, exact ID/title, metadata only:
upstream exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 10 hits, path/repo only, exact-ID paths
being a statement/dossier mirror path, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search, no proof on main by
path metadata**; Musemath-only regardless. No
bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`evenheis11_search.py`): exact diagonalisation of
`H = ∑ S_i · S_{i+1}` by magnetisation sector for even rings
`N = 4, 6, 8, 10, 12, 14`. Ground energies per site
`-0.500, -0.467, -0.456, -0.452, -0.449, -0.447`; the lowest
`Sz = 1` level (triplet `m = 1` candidate) sits above the ground
state by `1.000, 0.685, 0.523, 0.423, 0.356, 0.307`, exactly the
gap to the next `Sz = 0` level (the `m = 0` component) for
`N ≥ 6`, and well below the lowest `Sz = 2` level (gaps
`2.303, 1.849, 1.540, 1.317, 1.150` for `N = 6..14`). Full spectra
for `N = 4, 6, 8, 10`: ground degeneracy 1, first excited
degeneracy exactly 3 in every case. No proof for all even rings
and no counterexample found.

Proved in `EvenHeisSubcases.lean`: magnetisation bound
`|sz2| ≤ n`, spin-flip negates magnetisation, ferromagnetic
configurations attain `±n`, `2^n` configurations, exact `Sz = 0`
sector dimensions `6, 20, 70, 252, 924, 3432` and `Sz = 1`
dimensions `4, 15, 56, 210, 792, 3003` for rings of `4..14` sites,
particle--hole sector symmetry, bond-diagonal values `±1/4`,
diagonal ring energy at most `n/4` in absolute value with the
ferromagnetic configuration attaining `n/4`, exact two-spin
singlet eigenvalue `-3/4` and triplet eigenvalues `1/4` (all three
components), singlet--triplet gap exactly `1`, singlet/triplet
orthogonality, one-magnon dispersion shadow `n/4 - 1 + cos θ`
between `n/4 - 2` and `n/4` attaining `n/4 - 2` at `θ = π`,
abstract triplet degeneracy counting (three distinct indices at
one level force degeneracy at least three), unique ground level
lies strictly below every other level, scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem11.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty printed
theorems and none for the two sector-dimension tables. Early runs
proof-script errors only (sum-constant form, spin-flip case form,
`Fin n` numeral instance needing `NeZero n`, noncomputable
magnon energy, unused `norm_num`), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
