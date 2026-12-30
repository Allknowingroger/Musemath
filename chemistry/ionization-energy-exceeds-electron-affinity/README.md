# ionization-energy-exceeds-electron-affinity — non-progress subcases (entry 592)

Left to Solve chemistry iteration 2. Explicitly **non-progress**: own
explicit definitions, not claimed as the posed inequality for real
atoms, which is untouched (catalogue known: proved for two helium
atoms/ions and weaker hydrogen conditions; no general proof).

Desk outage (unparseable deals, batches a and b, two consecutive each)
meant no working lease, PLAN/result notes, or release were possible;
the problem was chosen from catalogue ID/title/known metadata only,
avoiding the chem1 done/dropped problems. Two other candidates were
searched first: atomic-ionization-energies-convexity and
atoms-bind-at-most-one-extra-electron are variant-crowded (variant
proof paths on upstream main by path metadata) and were dropped.
GitHub search of all of GitHub, exact ID/title, metadata only, for the
chosen problem: upstream exact-ID 0, all-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 11 hits, path/repo only
(upstream statement path, dossier/data/atlas mirrors), no `proofs/`
path. Verdict: non-duplicate, not crowded by exact search, no proof on
main by path metadata. No bodies/code/diffs/handoffs read or used,
nothing inadvertently seen, no rate limit hit.

Deep search (`ionization2_search.py`, shadow only): approximate
tabulated IE/EA values for 30 elements — minimum same-species gap
IE−EA 3.422 eV (Cs), minimum ratio IE/EA 3.42 (I), cross-species
margin min IE (Cs 3.894) − max EA (Cl 3.613) = 0.281 eV. Screened
model E(N)=−(N/2)(Z−s(N−1))² has IE−EA = s(2Z+2s−3sN), positive only
below an explicit N threshold and negative beyond it in the shadow;
quadratic repulsion model gap is exactly the pair repulsion.
No general proof found.

Proved in `IonizationAffinitySubcases.lean`: IE−EA equals the second
difference of E; the inequality at n is exactly strict convexity of E
at n; successive IEs telescope; nonpositive EA plus positive IE
suffices; quadratic model gap exactly b; screened shadow gap
s(2Z+2s−3sN) with explicit threshold; hydrogenic IE Z²/2 beats the
screened two-electron model affinity from E₂ = −(Z−5/16)² for Z > 5/32; charge-transfer
cost positivity, including the cross-species uniform-bound version;
EA at n equals IE at n+1, so the inequality everywhere is exactly
successive IEs growing; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1, `lake env lean` exit 0
(`checker-output-chem2.txt`), no sorry/admit/native_decide, axioms
as printed there. Early runs proof-script errors only, fixed with no
statement weakening, those runs' sorryAx not claimed.

Musemath only; nothing submitted upstream. Apache-2.0, credit
Allknowingroger.
