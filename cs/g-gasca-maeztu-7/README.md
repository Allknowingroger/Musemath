# g-gasca-maeztu-7 — non-progress subcases (entry 564)

Own explicit definitions, explicitly non-progress; the posed
Gasca–Maeztu conjecture for `n = 7` (catalogue known: proved
for `n ≤ 5`, `n = 6` computer-assisted, `n ≥ 7` open) is
untouched.  No interpolation-configuration classification,
maximal-line structure theorem, or counterexample is given.

Proved: the triangular lattice / monomial count
`2 * card (lattice n) = (n+1)(n+2)` (`two_mul_card_lattice`),
hence 36 points at `n = 7` (`card_lattice_seven`), successive
counts differing by `n + 2` (`card_lattice_succ`), membership
as the degree bound `i + j ≤ n` (`mem_lattice_iff`), and the
three sides of the degree-seven lattice each containing eight
lattice points (`sides_seven`); two distinct points lie on a
common coefficient-form line (`exists_line_through`); along a
non-vertical line the second coordinate is determined by the
first (`snd_eq_of_mem_of_fst_eq`), dually for non-horizontal
lines (`fst_eq_of_mem_of_snd_eq`), so a finite point set on a
non-vertical line has at most as many points as distinct first
coordinates (`card_le_card_image_fst`); a real polynomial of
degree at most seven vanishing at eight distinct points is
zero (`eq_zero_of_degree_le_seven`), with interpolation
uniqueness for two such polynomials agreeing at eight points
(`eq_of_degree_le_seven_agree`); pair-counting arithmetic
(`pair_count_window`); `main_subcase`.

GitHub all-search exact ID/title metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code search 47 hits, path/repo only, including many variant
`proofs/` paths and reduction paths on upstream main, plus
dossier/data/atlas mirrors.  Verdict: variant-crowded at
variant level, no exact-ID proof path.  No
bodies/code/diffs/handoffs read, nothing copied or used.
Musemath-only regardless.  Nothing upstream.

Verification: Lean/Mathlib 4.33.1 exit 0, no
sorry/admit/native_decide, no linter warnings final run,
axioms exactly [propext, Classical.choice, Quot.sound] for
all ten printed theorems.
