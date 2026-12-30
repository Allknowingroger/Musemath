# lieb-thirring-semiclassical-gamma-one-three-dimensions — non-progress subcases (entry 625)

Left to Solve chemistry iteration 35 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk outage):
whether the Thomas-Fermi kinetic energy bound with the
semiclassical constant is a lower bound in three dimensions
(Lieb-Thirring conjecture, gamma = 1). That problem is
untouched here: no proof or counterexample for general
orbital families / potentials is given, and spin-degeneracy
conventions for the constant are not pinned.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved, dealing stopped
under the two-consecutive-outage rule; no working lease,
PLAN/result notes, or release were possible. Chosen from
stored catalogue ID/title metadata, avoiding chem1-34
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 0, all-GitHub exact-ID 0, exact-title
0, repositories 0; code search 13 hits, path/repo only,
exact-ID paths being the upstream statement path and a
dossier mirror, no `proofs/` path. Verdict: **non-duplicate,
not crowded by exact search**, no proof on main by path
metadata; Musemath-only regardless. No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`liebthirring35_search.py`): kinetic-energy /
integral-of-rho^(5/3) ratios. Semiclassical constant
C_TF = (3/10)(3 pi^2)^(2/3) approx 2.871234. Fermi gas at
spin degeneracy two has ratio exactly C_TF (spinless ratio
2^(2/3) C_TF, a convention warning). One-orbital Gaussian
ratio approx 5.070, hydrogen 1s approx 4.965. Harmonic-
oscillator closed shells, spin degeneracy two, ratios fall
3.194, 3.010, 2.950, 2.922, 2.907, 2.898 for shells up to
0..5 (112 electrons). Hydrogenic shells n <= 1..6, spin
degeneracy two, ratios fall 3.128 to 2.950 (182 electrons).
All tested ratios above C_TF, approaching it from above;
finite families prove nothing for general orbitals.

Proved in `LiebThirringSubcases.lean`: C_TF positivity, cube
identity 243 pi^4/1000, bounds 2.87 < C_TF < 2.88;
Fermi-gas equality shadow at spin degeneracy two; Weyl
density shadow; scaling ratio invariance and bound scaling;
t^(5/3) midpoint convexity, superadditivity, two-cell
Jensen; weighted AM-GM Young shadow 5 s^3 v^2 <= 3 s^5 +
2 v^5 with factorisation, normalised Legendre shadow and
equality case; eigenvalue negative-part nonnegativity,
values, antitonicity, finite-sum antitonicity and bound;
gamma monotonicity shadow on |E| <= 1; density-mass and
kinetic-nonnegativity finite shadows; constant-density
identity; search windows; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem35.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all twenty-six
printed theorems. Early runs: missing cached convexity
module import replaced, pi-bound lemma names corrected,
proof-script errors only (field_simp closing goals, rpow
placeholder in superadditivity, gamma exponent lemma needing
positive base / positive exponent hypothesis added, unused
variable), fixed with no statement weakening beyond that
disclosed hypothesis, those runs' sorryAx not claimed; lake
by elan path from the main snapshot.

Entry 625 QUEUED behind 624; no posting/card attempted,
nothing upstream. Next entry 626. Skip
lieb-thirring-semiclassical-gamma-one-three-dimensions as a
fresh attempt without a new semiclassical-constant proof or
counterexample method.
