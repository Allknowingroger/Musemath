# saw-3d-polynomially-subballistic — non-progress subcases (entry 623)

Left to Solve chemistry iteration 33 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
is a long polymer chain in three dimensions shorter than its
length by a power? No exact statement was extracted (desk
outage, below); that question is untouched here — no polynomial
subballistic bound, or refutation, for the typical displacement
of three-dimensional self-avoiding walks is proved.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem33.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--32 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only,
for the chosen problem: upstream exact-ID 0, all-of-GitHub
exact-ID 0, exact-title 0, repositories 0; code search 11
hits, path/repo only, exact-ID paths being the upstream
statement path and a dossier mirror, no `proofs/` path.
Verdict: **non-duplicate, not crowded by exact search, no
proof on main by path metadata**; Musemath-only regardless.
Dropped crowded candidates searched first, metadata only:
`polymer-collapse-transition-exists` (variant reduction path
on upstream main) and
`tfdw-atom-existence-masses-interval` (variant proof and
reduction paths on upstream main). No bodies/code/diffs/
handoffs read or used, no rate limit hit.

Deep search (`saw33_search.py`): exact DFS enumeration of
3D self-avoiding walks to n=13 (first step fixed, counts
multiplied by six; c13 = 943974510), giving mean squared
end-to-end displacement <R2> = 23.052131 at n=13, rms/n =
0.369328 falling steadily from 1 at n=1, fraction with
|R| >= n/2 down to 0.103489 at n=13, and effective exponent
nu_eff(n-2 -> n) between 0.603 and 0.617 for n=3..13.
Rosenbluth sampling (20000 trials each, shadow only) gave
rms/n about 0.2650, 0.2005, 0.1619, 0.1236 at
n = 30, 60, 100, 200, with log(rms)/log(n) about 0.605--0.610.
Consistent with subballistic typical displacement, but finite
enumeration and sampling prove no asymptotic power saving.

Proved in `SawSubballisticSubcases.lean`: six unit steps have
squared/ell1 length one, coordinate sum +-1, no zero step,
negation closure; displacement additivity over concatenation;
ell1 displacement at most n and the trivial ballistic bound
squared displacement at most n^2; displacement coordinate-sum
and squared-length parity equal to n mod 2; no return to the
origin in an odd number of steps; straight walk attains n^2;
abstract subballistic bound implies ratio bound
a(n)/n <= C n^(-delta); Markov count shadow and mean-square
bound; walk-count bound shadow 6*5^(n-1); enumeration and
exponent windows; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem33.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` or subsets
`[propext, Quot.sound]` / `[propext]` for twenty-three printed
theorems. Early runs proof-script errors only (abs_add name,
ModEq commutativity form, squared-parity form, straight-walk
cast, rpow rewrite form, unannotated fraction elaboration in
the enumeration window), fixed with no statement weakening,
those runs' sorryAx not claimed; lake by elan path from the
main snapshot.

Entry 623 QUEUED behind 622; no posting/card attempted,
nothing upstream. Next entry 624. Skip
saw-3d-polynomially-subballistic as a fresh attempt without a
new subballistic-bound or counterexample method.
