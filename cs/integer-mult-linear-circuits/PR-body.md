# integer-mult-linear-circuits — non-progress subcases (entry 547)

Explicitly non-progress; own explicit definitions, not claimed
as the posed target. Whether `n`-bit integer multiplication
has linear-size Boolean circuits is untouched.

Proved: product width below `2^(2n)` with high/low halves
below `2^n` and the low half depending only on low halves;
maximum product needs the top bit for `n ≥ 2`; least
significant bit is AND of least significant bits; sensitivity
adding `2^i` changes the product by `2^i * y`; every input
bit position can influence the middle output bit; Karatsuba
identity and leaf-AND count `3^k` on `2^k` bits, square
exceeding `(2^k)^3` for `k ≥ 1`; schoolbook AND count `n^2`;
`n log n` scale exceeds fixed linear bounds eventually;
shift/split formulas.

GitHub all-search exact ID/title metadata only: upstream 0,
all-GitHub 0, exact-title 0, repositories 0, code 10 hits
path/repo only, no `proofs/` path. Non-duplicate, not
crowded by exact search; Musemath-only regardless. No bodies
read, nothing copied. Nothing upstream.
