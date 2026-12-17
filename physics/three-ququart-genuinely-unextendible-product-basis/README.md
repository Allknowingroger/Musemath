# Three-ququart genuinely unextendible product basis — computational subcase

Explicitly **non-progress** Lean subcase. Whether 24 pairwise
orthogonal product vectors in ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴ can form a genuinely
unextendible product basis is untouched.

`ComputationalUPBExtendible.lean` models the space as functions
`Fin 4 × Fin 4 × Fin 4 → ℂ` and proves:

- computational product-basis vectors are nonzero
  (`basisVec_ne_zero`), are triple products with nonzero factors
  (`basisVec_prod`), and are products across each cut `A|BC`,
  `B|CA`, `C|AB` (`basisVec_cutA`, `basisVec_cutB`, `basisVec_cutC`);
- distinct computational triples give orthogonal vectors, with
  inner product `1` on the diagonal (`inner_basisVec`);
- any family of 24 computational product states leaves some
  computational triple unrepresented, since `24 < 64`
  (`exists_unrepresented`);
- hence every such 24-family is extendible across every cut: the
  unrepresented triple's basis vector is a nonzero product vector
  across every cut orthogonal to all 24 states
  (`computational_family_extendible`).

Lean v4.33.1 / Mathlib v4.33.1 pinned, `lake env lean` exit 0, no
`sorry`/`admit`/`native_decide`, `#print axioms` standard only
`[propext, Classical.choice, Quot.sound]`. One Lean file, no
claim.json (Lean contract).

Crowding unverified (desk metadata for physics carries no open-PR
count), othersWorking 0 at lease. Handoff/review bodies not read or
used; no upstream code read or copied; independently written.
Nothing submitted upstream (Musemath entry 186 queued behind
entries 160–185).
