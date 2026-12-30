# hohenberg-kohn-theorem-lieb-potential-class — non-progress subcases (entry 627)

Left to Solve chemistry iteration 37 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (from catalogue
title; exact desk statement not extracted, desk outage):
whether the Hohenberg–Kohn theorem holds for all potentials
of Lieb's class. That problem is untouched here: nothing is
proved about Lieb's potential class, Coulomb systems,
degenerate ground states, or densities vanishing on sets of
positive measure.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved, dealing stopped
under the two-consecutive-outage rule; no working lease,
PLAN/result notes, or release were possible. Chosen from
stored catalogue ID/title metadata, avoiding chem1–36
done/dropped problems. Disclosure: a catalogue `known` field
seen in an earlier iteration contains an explicit degree-4
formula for a sibling entry; it was not used or copied, and
`known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 4 results, 0 exact; all-of-GitHub
exact-ID 0; exact-title 0; repositories 0; code search 12
hits, path/repo only, exact-ID paths being the upstream
statement path and a dossier mirror, no `proofs/` path.
Verdict: **non-duplicate, not crowded by exact search**, no
proof on main by path metadata; Musemath-only regardless.
No bodies/code/diffs/handoffs read or used, no rate limit hit.

Deep search (`hohenberg37_search.py`): one-electron rings
(500 random potentials, 4–12 sites, hopping −1): ground
wavefunction nowhere vanishing in every trial (min |psi|
5.05e-05, min gap 0.0624), and the potential reconstructed
from the density/wavefunction via v_i = E − (T psi)_i/psi_i
matched the original up to a constant to 2.33e-11.
Constant shift 3.7 changed the energy by exactly 3.7 and
the density by 2.22e-16. Two spinless electrons on six sites
with nearest-neighbour repulsion (200 random potential
pairs): both Hohenberg–Kohn variational slacks were
positive (min 0.0141, median 0.290), density summed to 2,
and the closest density pair among potentials differing by
more than 1 in norm (mod constants) was still 0.157 apart
in density. Finite-lattice shadows prove nothing for
Lieb's class.

Proved in `HohenbergKohnSubcases.lean`: pairing linearity
in each argument; constant potential shift shifts the
pairing by c·N; wavefunction density nonnegativity and
normalisation; the two variational inequalities imply
pair (v−w) (rho−sigma) ≤ 0; both inequalities cannot be
strict for a shared ground density (HK contradiction
shadow); gap-sum vanishing under zero monotonicity pairing;
one-electron potential reconstruction where psi ≠ 0; two
potentials sharing a nowhere-vanishing wavefunction differ
by the constant E−E'; pairing against all densities
determines the potential, and against all zero-mass
densities determines it up to a constant; a nonnegative
potential difference pairing to zero against a strictly
positive density vanishes; two-density concavity shadow;
Coulomb potential sign and charge antitonicity; search
windows; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem37.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
[propext, Classical.choice, Quot.sound] for all twenty-two
printed theorems. Early run proof-script errors only
(Pi.single type inference, min-affine simp form, deprecated
push_neg, unused variable), fixed with no statement
weakening, that run's sorryAx not claimed; lake by elan
path from the main snapshot.

Entry 627 QUEUED behind 626; no posting/card attempted,
nothing upstream. Next entry 628. Skip
hohenberg-kohn-theorem-lieb-potential-class as a fresh
attempt without a new method for Lieb's potential class
(e.g. a degeneracy/vanishing-density argument).
