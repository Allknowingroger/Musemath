# integer-mult-linear-circuits — non-progress subcases (entry 547)

Own explicit definitions, explicitly non-progress; whether
`n`-bit integer multiplication has Boolean circuits of linear
size `O(n)` is untouched. No linear-size construction and no
superlinear lower bound is given. Catalogue known:
`O(n log n)` circuits (Harvey–van der Hoeven); no superlinear
lower bound.

Proved: the product of two `n`-bit numbers is below
`2^(2n)` (`mul_lt_pow_two_mul`), its high and low `n`-bit
halves are below `2^n` (`high_lt`, `low_lt`), and the low
half depends only on the low halves of the factors
(`low_mul_mod`); the maximum product `(2^n - 1)^2` needs the
top bit for `n ≥ 2` (`max_product_top_bit`); the least
significant product bit is the AND of the least significant
factor bits (`bit_zero_mul`); adding `2^i` to one factor
changes the product by exactly `2^i * y`
(`add_pow_mul`, `sensitivity_ne`), and every input bit
position can influence the middle output bit `n - 1`
(`middle_bit_influenced`); the Karatsuba identity
(`karatsuba_identity`); the Karatsuba leaf-AND count on
`2^k` bits is `3^k` (`karatsubaLeaf_eq`), whose square
exceeds `(2^k)^3` for `k ≥ 1`
(`karatsuba_superlinear_scale`); the schoolbook
partial-product AND count is `n^2`
(`schoolbook_and_count`); the `n log n` scale exceeds any
fixed linear bound `C * n` once `log₂ n > C`
(`linear_lt_nlogn_scale`); shift and split product formulas
(`shift_mul`, `split_product`); `main_subcase` combines
width, sensitivity, middle-bit influence and the Karatsuba
count.

Side probes (not formalised, mult152_search.py): a crude
schoolbook model (`n^2` ANDs plus full adders at 5 gates)
gives 11,524,096 gates at `n = 1024`, a factor 1125.4 over
`n log₂ n`; Karatsuba leaf ANDs are 59,049 at `n = 1024`;
the sensitivity identity held with 0 mismatches for
`x, y < 64`; the middle output bit is influenced by all
`2n` input bits for `n = 2..8` by exact brute force; the
maximum product has exactly `2n` bits for `n ≥ 2` in the
tested range. No linear-size construction and no
superlinear lower bound found.

GitHub all-search exact ID/title, metadata only: upstream
exact-ID 0, all-GitHub exact-ID 0, exact-title 0,
repositories 0; code search 10 hits, path/repo only
(upstream statement path, dossier/data/atlas mirrors), no
`proofs/` path. Non-duplicate, not crowded by exact search,
no proof on main by path metadata; Musemath-only regardless.
No bodies/code/diffs/handoffs read, nothing copied, no rate
limit hit. Nothing upstream.
