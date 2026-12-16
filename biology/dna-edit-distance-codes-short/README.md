# Quaternary edit-distance code, n=6, d>=4: 27 words (non-progress)

Explicit code of 27 distinct words over {A,C,G,T}^6 with pairwise
Levenshtein (insertion/deletion/substitution) distance at least 4,
listed in `run.py`. The claimed interval [27, 27] is the exact size
of this code, hence a certified lower bound E_4(6,4) >= 27.

**Explicitly non-progress / duplicate-disclosed.** The brief records
30 <= E_4(6,4) <= 32 (maintained table, 5 Dec 2026), and certified
progress would be a 31-word code or an upper bound <= 31. This
27-word code beats neither; it is below the known lower bound 30.
There are 5 open pull requests on this problem (#61, #237, #510,
#558, #786 at lease time, 6 reported lately); handoff and review
bodies were not read or used, no upstream code was read or copied,
and no Builds-on is claimed. Open work may already certify more.

## Method

The code was found by heuristic search (not part of the certificate):
the conflict graph on all 4^6 = 4096 words (edge iff edit distance
< 4; degrees 693..1155, mean 974) was searched for a large
independent set by randomized greedy refill with random kicks, then
plateau (1,1)-swaps from the best set found. Bounded runs reached
27 and did not reach 28; that is heuristic only and nothing is
claimed from the search itself.

## Error analysis

There is no numerical error to analyse: `run.py` recomputes the
exact Levenshtein distance of every one of the 351 pairs by integer
dynamic programming (unit-cost insertion, deletion, substitution),
asserts all words are distinct, of length 6 over {A,C,G,T}, and
that the minimum pairwise distance is at least 4, then prints the
exact size as the interval. The only trust assumption is that the
printed interval is read as the size of this explicit code (a lower
bound on E_4(6,4)), not as the value of E_4(6,4) itself.
