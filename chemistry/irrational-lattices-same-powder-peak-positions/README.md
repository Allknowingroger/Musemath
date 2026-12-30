# irrational-lattices-same-powder-peak-positions — non-progress subcases (entry 621)

Left to Solve chemistry iteration 31 (general catalogue).
Explicitly **non-progress**: own explicit definitions, not
claimed as the posed problem. Posed target (catalogue title):
which non-rational lattices can give the same powder peak
positions? No exact statement was extracted (desk outage,
below); that question is untouched here — no classification
of non-rational lattices with a given powder spectrum is
proved or refuted.

Scouting: desk batches a and b each returned two unparseable
HTTP 503 deals, no lease identifier saved
(`leaseschem31.log`), dealing stopped under the
two-consecutive-outage rule, no explicit-lease probe spent;
chosen from stored catalogue ID/title metadata, avoiding
chem1--30 done/dropped. **No working lease, PLAN/result notes,
or release were possible.** Disclosure: a catalogue `known`
field seen in an earlier iteration contains an explicit
degree-4 formula for a sibling entry; it was not used or
copied, and `known` fields were not printed in this iteration.

GitHub search of all of GitHub, exact ID/title, metadata only,
for the chosen problem: upstream exact-ID 2 results, 1 exact
(an exact-ID review title stating the statement matches the
source conjecture and no earlier proof was found — title only
seen, nothing read or used); all-of-GitHub exact-ID 0,
exact-title 0, repositories 0; code search 11 hits, path/repo
only, exact-ID paths being a statement/dossier mirror, no
`proofs/` path. Verdict: **review-crowded at review level, no
proof on main by path metadata**; Musemath-only regardless.
Dropped crowded candidates searched first, metadata only:
`lennard-jones-space-ground-state-hcp` (variant proof path on
upstream main), `altan-convex-benzenoid-excess-nullity`
(exact-ID review title claiming a faithful new proof), and
`nut-fullerenes-every-even-frustration` (exact-ID review title
claiming a constructive family settles the conjecture; its
all-of-GitHub search then hit a GitHub 403 rate limit and that
search scope was stopped — no further GitHub queries this
iteration). No bodies/code/diffs/handoffs read or used.

Deep search (`powder31_search.py`): squared-length spectra
for square, rectangular (aspect `√2` and `2`), hexagonal,
rhombic and oblique Gram matrices; first peaks square
`1,1,1,1,2,...`, hexagonal six `1`s then `3`s, rectangular
`√2` peaks `1/√2, √2, 3/√2, 2√2, ...` with integral ratios
`1,2,3,4,6,8,9,11,12,16`. A grid search over Gram entries
found exact spectrum collisions only between different bases
of the same lattice (shear reparametrisations, e.g.
`(0.7,0.7,0.2)` versus `(0.7,1.0,0.5)`), no non-isometric
collision at the searched resolution; three-dimensional
diagonal lattices tabulated for comparison. No classification
found.

Proved in `PowderPeakSubcases.lean`: peak form basics
(antipode pairing, swap/sign symmetries, scale invariance of
ratios); completing the square, nonnegativity and positivity
under `b² < ac`; shear basis change reparametrising the same
peak set; the three basis peaks recover the Gram entries;
rational Gram entries with a common denominator put peaks in
`(1/d)ℤ`, and a common real factor puts all peaks in `tℤ`;
the irrational rectangular lattice `√2, 0, 1/√2` has peaks
`(2m²+n²)/√2` with Gram ratio `2` and determinant `1`; square
peaks are sums of two squares with first peaks `1,2,4,5`;
hexagonal six unit peaks, peak `3`, determinant `3/4`;
reduced-form minimum shadow (if `0 < a ≤ c` and `2|b| ≤ a`,
every nonzero peak is at least `a`); determinant scaling;
search ordering; scale arithmetic; `main_subcase`.

Verification: Lean/Mathlib 4.33.1 `lake env lean` exit 0
(`checker-output-chem31.txt`), no sorry/admit/native_decide,
no linter warnings final run, axioms exactly
`[propext, Classical.choice, Quot.sound]` for twenty-five
printed theorems, `[propext, Quot.sound]` for `Q_antipode`.
Early runs proof-script errors only (multiplication-order
lemma forms, extra/missing ring after norm_num/field_simp,
reduced-shadow bound strength, cast/abs forms), fixed with no
statement weakening, those runs' sorryAx not claimed; lake by
elan path from the main snapshot.

Entry 621 QUEUED behind 620; no posting/card attempted,
nothing upstream. Next entry 622. Skip
irrational-lattices-same-powder-peak-positions as a fresh
attempt without a new powder-spectrum classification method.
