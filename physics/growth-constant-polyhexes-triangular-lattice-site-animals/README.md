# Growth constant of polyhexes — certified enclosure [3.68, 5.91]

Problem: `growth-constant-polyhexes-triangular-lattice-site-animals`.
A polyhex with `n` cells is a connected set of `n` sites of the
triangular lattice, counted up to translation; `H(n)` is their
number and `lambda_H = lim H(n)^(1/n)` is the growth constant.

## Result

`3.68 <= lambda_H <= 5.91`, certified by `run.py` in exact
arithmetic (runtime about 20 seconds).

## Lower end (own computation)

`run.py` enumerates, by Redelmeier's algorithm with bitmasks,
every connected set of up to 11 triangular-lattice sites
containing the origin. Each translation class of size `n` has
exactly `n` translates containing the origin, so
`H(n) = (count containing the origin) / n`. The enumeration
reproduces the brief's sequence
`H(1..8) = 1, 3, 11, 44, 186, 814, 3652, 16689` and gives
`H(11) = 1716033` (asserted in the program).

Klarner's concatenation argument gives
`H(m) H(n) <= H(m+n)`, so `lambda_H = sup_n H(n)^(1/n)` and in
particular `lambda_H >= H(11)^(1/11)`. The program checks the
exact rational inequality `(368/100)^11 <= 1716033`, hence
`lambda_H >= 3.68`. No floating-point arithmetic is used in
the certificate; the enumeration is exact integer counting on
a grid large enough (radius 10) to contain every 11-site
animal through the origin.

## Upper end (brief allowance)

`5.91` is the brief's stated refereed allowance (Voege and
Guttmann 2003), not a new computation.

## Honest caveat

This is **not progress**: the brief's progress bar is a lower
end above `4.8049` or an upper end below `5.9047`, and neither
is met. It is a rigorous enclosure by explicit computation,
with the lower end far weaker than the published `4.8049`.
Crowding is unverified (no GitHub search was made for this
iteration). No upstream proof or pull request body was read or
copied. Prepared only — not submitted upstream.
