# dissipation-coherence-uniform-fewer-32-states — non-progress subcases (entry 645)

Left to Solve chemistry iteration 55 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title;
exact desk statement not extracted): can a uniform oscillator
with fewer than 32 states beat the dissipation–coherence bound?
The posed notions of uniform oscillator and of the bound are
unpinned here. Shadow used: uniform unicyclic ring, forward
rate `kf` and backward rate `kb` on every edge, coherence
`mean^2/variance = N(kf-kb)/(kf+kb)`, affinity `N log(kf/kb)`.
This is a File entry whose checker is not ready, so it cannot
be settled on the desk; a verified Lean subcase is not a
settlement, and "proof accepted · statement being verified"
elsewhere is not settled chemistry.

Scouting: desk batches a/b dealt done
`molecular-graph-global-rigidity-conjecture` and
`rock-salt-densest-packing-of-two-sphere-sizes`, dropped
`tfdw-atom-existence-masses-interval` and
`counting-molecules-halting-versus-stable`; all four scout
leases released ok=True. Candidates dropped on GitHub titles
only: `decoupled-molecules-bidegree-four-three-root-count`
(open infra checker title) and
`nut-fullerenes-every-even-frustration` (exact-ID review title
claiming a constructive family; external dossier path also
seen, path/repo only, nothing read or used). Chosen from
stored catalogue ID/title metadata, avoiding chem1-54
done/dropped problems; explicit lease attempt returned
`not_available` (File entry), so no working lease, PLAN/result
notes, or release were possible. Disclosure: a catalogue
`known` field seen in an earlier iteration contains an
explicit degree-4 formula for a sibling entry; it was not used
or copied, and `known` fields were not printed in this
iteration.

GitHub search of all of GitHub, exact ID/title, metadata
only: upstream exact-ID 1 returned, 0 exact; all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 5
hits, path/repo only, none exact, no `proofs/` path. Verdict:
**non-duplicate, not crowded by exact search**, no proof on
main by path metadata; Musemath-only regardless. No bodies,
code, diffs, or handoffs were read or used, no rate limit
hit. (An initial unauthenticated API probe of the dropped
decoupled candidate returned the infra title above and a 401
on code search; the connector search above is the verdict of
record for the chosen problem.)

Deep search (`dissipation55_search.py`,
`dissipation55b_search.py`): uniform-ring first-passage
coherence matched `N(1-r)/(1+r)` exactly at N=3,5,11,20,31,32
for backward/forward ratios 0.9 to 0.001, always below N and
below half the affinity (ratio to half-affinity falling
0.999 to 0.289); steady-current coherence `J/D` agreed.
Inhomogeneous rings (300 lognormal trials each): N=11 max
coherence 5.92, and 3 trials exceeded half the affinity at
small affinity (max ratio 1.54), so that shadow does not obey
the uniform bound and the posed definition matters; N=31 max
10.18, none over half. Uniform-stationary shadow
(`kf[i]=kb[i+1]+1`, 200 trials each): max coherence 5.53 at
N=11 and 13.40 at N=31, none over half the affinity.
Thresholds at N=31: coherence above 20/25/30/30.9 needs
ratio below 0.2157/0.1071/0.01639/0.001616 and affinity above
47.6/69.2/127.4/199.3. No posed example or impossibility
proof found.

Proved Lean subcases, explicitly non-progress
(`UniformDissipationCoherenceSubcases.lean`): coherence
nonnegativity; ring mean/variance positivity and coherence
closed form; coherence strictly below the state count, hence
below 32 for at most 31 states; ratio form; logarithmic
inequality `2(x-1)/(x+1) ≤ log x`; coherence at most half the
cycle affinity; affinity positivity; beating a target
`c < N` iff the rate ratio is below `(N-c)/(N+c)` (both
directions), in particular above 30 with 31 states needs
`kb/kf < 1/61`; monotonicity in state count, antitonicity in
backward rate; rate-scaling invariance of coherence and
inverse scaling of mean time; current coherence `J/D` equals
cycle-time coherence; entropy-rate shadow; search values;
`main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem55.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for all
twenty-four printed theorems; lake by elan path from the main
snapshot. Early runs proof-script errors only (field_simp
closing goals, a wrong-direction logarithmic step replaced
by Mathlib's `le_log_one_add_of_nonneg`, unused-variable
warnings, gcongr side goals), fixed with no statement
weakening, those runs' sorryAx not claimed.

Entry 645 QUEUED behind 644, no posting/card attempted;
nothing upstream. Next entry 646.
Skip `dissipation-coherence-uniform-fewer-32-states` as a fresh attempt without the exact posed
definitions or a new uniform-oscillator construction or
bound method.
