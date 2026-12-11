# Polyiamond growth constant — certified enclosure [2.46, 3.62]

Problem: `growth-constant-polyiamonds-honeycomb-site-animals`.
`T(n)` is the number of fixed polyiamonds with `n` cells
(edge-connected sets of unit triangles of the triangular
tiling, up to translation; equivalently site animals of
the honeycomb lattice) and
`lambda_T = lim T(n)^(1/n)`.

## Result

`2.46 <= lambda_T <= 3.62`, certified by `run.py` in
exact arithmetic (runtime about 8 seconds).

## Lower end (own computation)

Triangles are encoded `(i, j, o)` with `o = 0` up and
`o = 1` down; edge-neighbours are
`Up(i,j) ~ Down(i,j), Down(i-1,j), Down(i,j-1)` and
`Down(i,j) ~ Up(i,j), Up(i+1,j), Up(i,j+1)`.
`run.py` enumerates, by Redelmeier's algorithm with
bitmasks, every connected set of up to 14 triangles
containing `Up(0,0)`. A translation class of size `n`
has exactly as many translates containing `Up(0,0)` as
it has up triangles; summing over classes and using the
orientation-flipping symmetry to equate the total up
and down counts gives `T(n) = 2 * count_n / n`. The
enumeration reproduces the brief's sequence
`T(1..8) = 2, 3, 6, 14, 36, 94, 250, 675` and gives
`T(14) = 311751` (asserted in the program).

Bui (2023, Electron. J. Combin. 30(4) P4.38) proved
`T` is supermultiplicative, so
`lambda_T = sup_n T(n)^(1/n) >= T(14)^(1/14)`. The
program checks the exact rational inequality
`(246/100)^14 <= 311751`, hence `lambda_T >= 2.46`.
No floating-point arithmetic is used in the certificate.

## Upper end (brief allowance)

`3.62` is the brief's stated refereed allowance
(Barequet, Rote and Shalah, whose bound is
`1 + 2z + 3z^2 = 3.6107186...` for `2z^3 + z^2 = 1`),
not a new computation.

## Honest caveat

This is **not progress**: the brief's progress bar is a
lower end above `2.8578` or an upper end below
`3.6107186...`, and neither is met. It is a rigorous
enclosure by explicit computation, with the lower end
far weaker than the published `2.8578`. Crowding is
unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was
read or copied. Prepared only — not submitted upstream.
