# ferromagnetic-spin-ring-singlet-below-triplet — non-progress subcases (entry 597)

Left to Solve chemistry iteration 7. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed problem (is the lowest
singlet below the lowest triplet in even ferromagnetic Heisenberg
spin rings? catalogue known: checked by exact diagonalisation up to
L = 20, with L = 6 gaps 0.69722 against 0.71922 and L = 20 gaps
0.23203 against 0.23377 above the ground state; the lowest singlet
is proved unique), which is untouched. The Hamiltonian shadow is
H = −Σ Sᵢ·Sᵢ₊₁, ground state fully polarised at −L/4.

Desk outage (unparseable deals, batches a and b, two consecutive
each) meant no working lease, PLAN/result notes, or release were
possible; the problem was chosen from stored catalogue
ID/title/known metadata, avoiding the chem1–6 done/dropped
problems. Crowded candidates dropped on search metadata only:
`minimum-wiener-cubic-diameter-plus-one` (variant proof paths on
upstream main by path metadata),
`touching-close-packed-atoms-share-four-neighbours` (exact-ID issue
title claiming a proof-size exception for a variant), and
`counting-molecules-halting-versus-stable` (variant proof paths;
its all-of-GitHub/title issue searches hit a GitHub 403 rate limit
and that search scope was stopped — no further GitHub queries were
made this iteration). Nothing was read or used from any of these.

GitHub search of all of GitHub, exact ID/title, metadata only, for
the chosen problem (completed before the rate limit): upstream
exact-ID 0, all-of-GitHub exact-ID 0, exact-title 0, repositories
0; code search 12 hits, path/repo only, exact-ID paths being the
upstream statement path, one variant reduction path
(`reductions/ferromagnetic-spin-ring-singlet-below-triplet.R1.lean`)
and a dossier mirror, so no `proofs/` path by that metadata.
Verdict: **variant-crowded at reduction level, no exact-ID issue
and no proof on main by path metadata**; Musemath-only regardless.
No bodies/code/diffs/handoffs read or used.

Deep search (`ferro7_search.py`, exact diagonalisation with
total-spin classification by ⟨S²⟩): even rings L = 6, 8, 10, 12, 14
have singlet gaps 0.69722, 0.53950, 0.44108, 0.37343, 0.32393
below triplet gaps 0.71922, 0.55427, 0.45055, 0.37970, 0.32827,
the difference shrinking 0.02200 → 0.00433; L = 4 is an exception
(singlet gap 3 above triplet gap 2). Odd rings L = 5–13 reverse
(S = 3/2 below S = 1/2), as do even open chains L = 4–12 (triplet
below singlet). One-magnon gaps match 1 − cos(2π/L). Disclosure:
a first probe including L = 16 was too slow (dense diagonalisation)
and was killed and bounded to L ≤ 14. No proof found.

Proved in `FerroRingSubcases.lean`: magnetisation bound and parity,
so an Sz = 0 configuration forces an even ring; opposite pair-flip
preserves magnetisation; ferromagnetic bond-diagonal energies
−1/4 aligned, +1/4 anti-aligned, bond-list diagonal energy between
−m/4 and m/4 with −m/4 attained when aligned; exact two-spin
eigenvalues of −S₁·S₂ (singlet 3/4, all three triplets −1/4, so one
bond puts the singlet exactly 1 above the triplet); total-spin
S(S+1) values and monotonicity with the S ≤ n/2 bound; one-magnon
gap 1 − cos θ in [0, 2], zero at 0, two at π, even, half-angle
form; catalogue and own-table gap arithmetic; scale arithmetic;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem7.txt`), no sorry/admit/native_decide, no
linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twenty-three
printed theorems. Early runs proof-script errors only (parity
omega form, sum-update form replaced by a swap reindexing,
parentheses in a conjunction, noncomputable definition, simp
residue, one unused tactic removed), fixed with no statement
weakening, those runs' sorryAx not claimed; lake by elan path from
the main snapshot.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
