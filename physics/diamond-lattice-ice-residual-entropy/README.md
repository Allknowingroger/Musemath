# Diamond-lattice ice residual entropy — certified [3/2, 201/100], non-progress

Quantity: `w = lim E(D_n)^{1/N_n}`, where `E(D_n)` is the number of
Eulerian orientations (in-degree = out-degree = 2 at every vertex,
the ice rule) of a periodic diamond-lattice box `D_n` with `N_n`
vertices; the residual entropy per molecule is `k_B ln w`.

## Result

Certified interval **[3/2, 201/100] = [1.5, 2.01]**.
**Explicitly not progress**: the brief's progress bars are a lower
end above `1.5053744189` or an upper end below `1.52769873835`;
this interval meets neither (width `0.51`). The lower end is the
brief's explicitly allowed Pauling bound, cited; the upper end is
an elementary counting bound proved below, far weaker than the
known `(9/2)^{1/3} ≈ 1.651` the brief also allows citing.

## Lower end 3/2

The brief's quantity field explicitly allows `3/2` below for a
one-sided claim (Pauling's 1935 bound). This end is cited from the
brief, not proved here.

## Upper end 201/100 (counting via perfect matchings)

The diamond lattice is bipartite and 4-regular; a periodic box has
parts `A`, `B` of `n = N/2` vertices each.

*Orientations = 2-regular spanning subgraphs.* In an Eulerian
orientation, the edges oriented `A → B` form a spanning subgraph
`S` in which every `a ∈ A` has degree 2 (its out-degree) and every
`b ∈ B` has degree 2 (its in-degree). Conversely, given a spanning
2-regular subgraph `S`, orienting `S` from `A` to `B` and the
complementary 2-regular subgraph from `B` to `A` gives in-degree =
out-degree = 2 at every vertex. So `E(D_n)` equals the number of
spanning 2-regular subgraphs.

*Decomposition into perfect matchings.* A spanning 2-regular
bipartite subgraph is a disjoint union of even cycles, so its edge
set splits into an ordered pair `(M1, M2)` of disjoint perfect
matchings with `M1 ∪ M2 = S`. Distinct `S` give disjoint sets of
such pairs (the union recovers `S`), hence

`E(D_n) ≤ #{ordered pairs of disjoint perfect matchings}`.

*Bregman's bound.* A `d`-regular bipartite graph with parts of
size `n` has at most `(d!^{1/d})^n` perfect matchings (Bregman's
theorem on the permanent of a 0-1 matrix with row sums `d`).
There are at most `(4!^{1/4})^n = 24^{n/4}` choices for `M1`; for
each `M1` the remaining graph is 3-regular, giving at most
`(3!^{1/3})^n = 6^{n/3}` choices for `M2`. Therefore

`E(D_n) ≤ 24^{n/4} · 6^{n/3}`,

and with `N = 2n`,

`w ≤ 24^{1/8} · 6^{1/6} ≈ 2.0057 < 201/100`,

where the last inequality is the exact integer comparison
`(201/100)^24 > 24^3 · 6^4`, verified in `run.py`.

`run.py` also enumerates the counting step exactly on the finite
4-regular bipartite graph `K_{4,4}` (90 spanning 2-regular
subgraphs, 216 ordered disjoint perfect-matching pairs, and
`216^3 ≤ 24^3 · 6^4`), as an illustration of the argument; the
general steps are the bijection/decomposition above and Bregman's
theorem, the one standard named input.

## Disclosure

Duplicate/crowding status: desk metadata for physics carries no
open-PR count, so crowding is unverified; the scout lease showed
othersWorking 0 and the working lease showed othersWorking 1.
Handoff and review bodies were not read or used, no upstream code
was read or copied, and there is no Builds-on. This is an
independent elementary enclosure, honestly labelled non-progress
against both of the brief's bars.
