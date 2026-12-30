# mix-not-indexed — non-progress subcases (entry 539)

Own explicit definitions, explicitly non-progress; whether MIX
(words over a three-letter alphabet with equal letter counts) is
an indexed language is untouched. No indexed grammar and no
non-indexed proof is given.

Proved, with `InMix w` defined by equality of the three letter
counts in a word over `Fin 3`: the empty word is in MIX
(`inMix_nil`); MIX is closed under concatenation
(`inMix_append`), reversal (`inMix_reverse`), permutation of
positions (`inMix_perm`) and relabelling the alphabet by a
bijection (`inMix_map_equiv`); the three counts sum to the
length (`count_sum_length`), so a MIX word has length `3 * n`
with each count equal to `n` (`length_eq_three_mul_count_zero`,
`exists_length_eq`); no singleton is in MIX
(`not_inMix_singleton`) and `[0, 1, 2]` is (`inMix_abc`); the
block word `0^n 1^n 2^n` is in MIX (`inMix_blocks`), and more
generally `0^j 1^i 2^i` is in MIX exactly when `j = i`
(`blocks_iff`), the prefix-distinguishing shadow behind the
Myhill–Nerode obstruction to regularity. `main_subcase`
combines these.

Side probes (not formalised, mix144_search.py): MIX words of
length `3n` number `(3n)! / (n!)^3` — 6, 90, 1680, 34650 at
n = 1..4 — a fraction of all `3^(3n)` words falling from
0.2222 at n = 1 to 0.0270 at n = 10, with per-letter growth
rising towards 3 (2.6596 at n = 10, 2.9850 at n = 500).
Prefixes `0^i` are pairwise distinguished by suffixes
`1^i 2^i` for i < 12; Parikh vectors of MIX words of length
at most 12 are exactly the diagonal `(n, n, n)`, n ≤ 4.
Disclosure: a first growth-probe run overflowed converting a
large count to float and was replaced by exponent arithmetic.
No indexed grammar and no obstruction beyond regularity found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0, repositories
0 exact (11 non-matching counted only); code 13 hits path/repo
only, including variant proof paths
`proofs/mix-not-indexed.R1.H1.lean` and
`proofs/mix-not-indexed.R1.H2.lean` and a reductions path on
upstream main, plus dossier/data/atlas mirrors. Variant-crowded
at variant level, no exact-ID proof path; Musemath-only
regardless. No bodies/code/diffs/handoffs read, nothing copied.
Nothing upstream.
