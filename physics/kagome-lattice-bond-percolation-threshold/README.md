# Kagome lattice bond percolation threshold — certified enclosure

Claim: `p_c^bond(kagome) ∈ [0.375, 0.52649]`.

## Lower end (own computation)

Path counting: `θ(p) ≤ Σ_n c_n p^n`, where `c_n` counts self-avoiding
walks of `n` steps from a fixed vertex. A memory-8 finite automaton
(states: sublattice type of the head plus the relative positions of
the last 8 vertices; transitions forbid revisiting those 8 vertices,
so it counts a superset of self-avoiding walks) has 5,220 states.
The embedded positive integer vector `V` in `run.py` satisfies
`3 · Σ_{j∈trans[i]} V[j] ≤ 8 · V[i]` for every state `i`
(Collatz–Wielandt), verified in exact integer arithmetic, so the
automaton growth rate — hence the kagome connective constant `μ` —
satisfies `μ ≤ 8/3` and `c_n = O((8/3)^n)`. Thus `θ(p) = 0` for
`p < 3/8`, giving `p_c ≥ 3/8 = 0.375`.

Kagome sites are given in doubled coordinates in `run.py`
(sublattice representatives A=(0,0), B=(2,0), C=(1,1); every site
has degree 4, asserted).

## Upper end

The brief's stated allowance `0.526490` (Wierman 2017), not a new
computation.

## Honest caveat

Not progress: the brief's bar is a lower end above `0.522551` or an
upper end below `0.526490`; neither is met, and the lower end is far
weaker than the published `0.522551`. Crowding unverified (no GitHub
search this iteration). No upstream proof or pull-request body was
read or copied. Prepared only — not submitted upstream, not posted
to Musemath.

`run.py` re-derives the automaton and checks the vector in exact
arithmetic (~0.2 s) and prints `{"interval": ["0.375", "0.52649"]}`.
