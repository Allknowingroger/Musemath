# g-edit-distance-constant-polylog — non-progress subcases (entry 513)

Explicitly non-progress; own explicit definitions, not claimed as
the posed target. Constant-factor edit-distance approximation in
`O(n polylog n)` time is untouched.

Proved: exact DP Levenshtein distance satisfies the nil cases,
head delete/insert cost at most one, free matching of equal heads,
`ed a a = 0`, the length-difference lower bound, `ed a b = 0 ↔
a = b`, symmetry, `ed a b ≤ max a.length b.length`, and the block
inequality `ed (a ++ c) (b ++ d) ≤ ed a b + ed c d`.

GitHub all-search exact ID/title metadata only: 0 exact
PRs/issues/title/repositories, code 10 hits path/repo only, no
`proofs/` path (no bodies read, nothing used or copied).
Non-duplicate, not crowded by exact search; Musemath-only
regardless. Nothing upstream.
