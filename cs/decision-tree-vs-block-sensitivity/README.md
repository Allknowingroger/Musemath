# decision-tree-vs-block-sensitivity — non-progress subcases (entry 540)

Own explicit definitions, explicitly non-progress; whether
deterministic query complexity `D(f)` is at most quadratic in
block sensitivity `bs(f)` is untouched. No quadratic bound and
no separation is given. Catalogue known: `D(f) ≤ C(f)·bs(f) ≤
bs(f)³`, with `D = Ω(bs²)` separations.

Proved, with `flipBlock x B` flipping exactly the coordinates in
`B`, `Sensitive`/`BlockSensitive` defined by the output changing,
and `Certifies f x S` meaning agreement on `S` forces the same
output: flipping a block twice is the identity
(`flipBlock_flipBlock`); the empty block is never sensitive
(`not_blockSensitive_empty`); a singleton block is sensitive
exactly when its coordinate is
(`blockSensitive_singleton_iff`); pairwise disjoint nonempty
blocks number at most `n` (`card_family_le`, the `bs ≤ n`
shadow); the full coordinate set certifies (`certifies_univ`)
and certificates can be enlarged (`certifies_mono`); every
sensitive coordinate lies in every certificate
(`mem_of_sensitive`), so sensitivity is at most certificate size
(`card_sensitive_le`, the `s ≤ C` shadow); every sensitive block
meets every certificate
(`exists_mem_inter_of_blockSensitive`), so pairwise disjoint
sensitive blocks number at most any certificate's size
(`card_family_le_card_cert`, the `bs ≤ C` shadow); AND is
sensitive in every coordinate at the all-true input, OR at the
all-false input, and parity (defined via a `ZMod 2` sum) in
every coordinate at every input; quadratic-versus-cubic
arithmetic (`quadratic_le_cubic`, `cubic_window`).
`main_subcase` combines these.

Side probes (not formalised, bs145_search.py): exact `D`, `s`,
`bs`, `C` by brute force — AND/parity/majority at `n = 2,4,6,8`
have `D = n` with `bs = n, n, ⌈n/2⌉+1`-scale respectively;
`AND₂∘OR₂` (`n = 4`) and `AND₃∘OR₃` (`n = 9`) and their duals
have `D = n`, `bs = √n`, so `D/bs² = 1.000`, saturating the
quadratic scale; 60 random functions at `n = 6` had mean
`D = 5.97`, mean `bs = 5.43`, max `D/bs² = 0.24`. Disclosure:
a first larger probe run was too slow, was killed, and was
replaced by this bounded version. No quadratic bound and no
separation beyond the known scale found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0; code 12 hits path/repo only, including a variant proof path
`proofs/decision-tree-vs-block-sensitivity.R1.H1.lean` and a
reductions path on upstream main, plus dossier/data/atlas
mirrors. Variant-crowded at variant level, no exact-ID proof
path; Musemath-only regardless. No bodies/code/diffs/handoffs
read, nothing copied. Nothing upstream.
