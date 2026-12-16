# persistent-phylogeny-1-dollo-complexity — laminar gain/loss model, exact subcases

Left to Solve biology, Lean contract. **Explicitly non-progress**:
this does not decide whether the 1-Dollo (persistent perfect
phylogeny) decision problem is in P or NP-complete, and gives no
algorithm or hardness result.

Model: supports `S : ι → Finset α` (rows containing each character)
are realisable if there are gain sets `G` and loss sets `L`, jointly
laminar (all gain/loss leaf sets pairwise disjoint or nested, as
clades of one rooted tree must be), with `L i ⊆ G i` and
`S i = G i \ L i` — each character gained exactly once, lost at
most once.

Proved in `PersistentPhylogeny.lean` (sorry-free, standard axioms
only):

- `realizable_two`: every matrix with at most two characters is
  realisable (gain both on `S 0 ∪ S 1`, lose each where only the
  other is present), so no obstruction involves only two characters;
  `realizable_one` likewise.
- `realizable_of_laminar` / `laminar_of_zero_loss`: zero-loss
  (perfect phylogeny) realisability is exactly laminarity of the
  supports.
- Closure: subfamily restriction (`realizable_comp`), row
  relabelling (`realizable_image`), adjoining a constant character
  (`realizable_option_const`).
- `realizable_compl_singleton` + `not_laminar_three`: supports
  `univ \ {c}` are realisable with one loss each but, for three
  characters, not laminar — one loss genuinely adds power.
- `full_support_forces` / `empty_support_forces`: boundary
  characters force gain/loss in any realisation.

Duplicate-disclosed: 8 open PRs (#69, #311, #340, #436, #481,
#537, #566, #588) may already certify this or stronger;
handoff/review bodies were not read or used, no upstream code was
read or copied, independently written. Nothing submitted upstream.
