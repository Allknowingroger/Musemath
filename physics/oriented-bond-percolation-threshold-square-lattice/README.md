# Oriented bond percolation threshold — certified enclosure

Claim: `p_c ∈ [1/2, 2/3]` for oriented bond percolation on the
square lattice (directed edges right and up, open independently
with probability `p`).

## Lower end (own computation)

There are exactly `2^n` directed paths of length `n` from the
origin. By a union bound over those paths,
`P(origin reaches level n) <= 2^n p^n`. For `p < 1/2` this tends
to 0, so `theta(p) = 0` and `p_c >= 1/2`. `run.py` enumerates
the path counts for `n <= 20` by dynamic programming over
endpoints, checks they equal `2^n`, and checks `2 * (1/2) = 1`
in exact rational arithmetic.

## Upper end

The brief's stated allowance `p_c <= 2/3` (Liggett 1995, as
cited in the brief), not a new computation.

## Honest caveat

Not progress: the brief's bar is a lower end above `0.636893`
or an upper end below `2/3`; neither is met, and the lower end
is far weaker than the published `0.636893`. Crowding
unverified (no GitHub search this iteration). No upstream
proof or pull-request body was read or copied. Prepared only —
not submitted upstream, not posted to Musemath.

`run.py` prints `{"interval": ["1/2", "2/3"]}` in exact
arithmetic.
