# Klarner's constant — certified enclosure [2.98, 4.53]

Problem: `klarner-constant-polyomino-growth`.
`A(n)` is the number of fixed polyominoes with `n` cells
(edge-connected sets of cells of `Z^2`, up to translation)
and `lambda = lim A(n)^(1/n)` is Klarner's constant.

## Result

`2.98 <= lambda <= 4.53`, certified by `run.py` in exact
arithmetic (runtime about 16 seconds).

## Lower end (own computation)

`run.py` enumerates, by Redelmeier's algorithm with
bitmasks, every edge-connected set of up to 12 cells
containing the origin. Each translation class of size `n`
has exactly `n` translates containing the origin, so
`A(n) = (count containing the origin) / n`. The
enumeration reproduces the brief's sequence
`A(1..7) = 1, 2, 6, 19, 63, 216, 760` and gives
`A(12) = 505861` (asserted in the program).

Concatenation gives `A(m) A(n) <= A(m+n)`, so
`lambda = sup_n A(n)^(1/n)` and in particular
`lambda >= A(12)^(1/12)`. The program checks the exact
rational inequality `(298/100)^12 <= 505861`, hence
`lambda >= 2.98`. No floating-point arithmetic is used
in the certificate; the enumeration is exact integer
counting on a grid large enough (|x|, |y| <= 11) to
contain every 12-cell animal through the origin.

## Upper end (brief allowance)

`4.53` is the brief's stated refereed allowance
(Barequet and Shalah 2022, whose bound is `4.5252`), not
a new computation.

## Honest caveat

This is **not progress**: the brief's progress bar is a
lower end above `4.00253` or an upper end below
`4.29569`, and neither is met. It is a rigorous
enclosure by explicit computation, with the lower end
far weaker than the published `4.00253`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied. Prepared only — not submitted upstream.
