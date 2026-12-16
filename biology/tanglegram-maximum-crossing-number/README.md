# Tanglegram crossing number: an explicit size-16 tanglegram with crt = 47

## Claim

The interval is [47, 47]: the explicit size-16 tanglegram below has
crossing number crt(T) = 47 exactly. Hence gamma(16) >= 47, three more
than the published construction value gamma(16) >= 44 recorded in the
brief (the i = 4 case of gamma(2^i) >= (1/2)C(2^i,2) - i*2^(i-2)).
This does not determine gamma(16) exactly; the brief's upper bound
is 56.

## The tanglegram

Both trees are balanced binary trees on leaves 0..15 and the matching
joins leaf i of L to leaf i of R.

- L: balanced tree with leaf sequence 0,1,2,...,15.
- R: balanced tree with leaf sequence
  0, 14, 4, 8, 6, 10, 2, 12, 9, 1, 5, 13, 3, 11, 15, 7
  (i.e. R = ((((0,14),(4,8)),((6,10),(2,12))),
             (((9,1),(5,13)),((3,11),(15,7))))).

It was found by heuristic local search / simulated annealing over
tree shapes and leaf labellings, scoring candidates by the exact
crt evaluation below. The search itself is not part of the
certificate; run.py verifies the exhibited tanglegram from scratch.

## Exact verification (run.py, standard library only)

A layout fixes the child order at every internal vertex. Fix a
layout of L. For a pair of matching edges {a, b}, crossing status
depends only on the flip at the lowest common ancestor v of a and b
in R: if a, b lie in different child subtrees A, B of v, then with A
drawn before B the pair crosses iff a comes after b in the L order.
So for this L layout the optimal R layout contributes, independently
at each internal vertex v of R,

    min(x_v, |A|*|B| - x_v),
    x_v = #{(a, b) in A x B : a before b in the L order},

and crt(T) is the minimum of the sum over all 2^15 layouts of L.
run.py enumerates every L layout in exact integer arithmetic and
obtains 47. It also checks the symmetric computation (roles of L
and R swapped, same value) and reproduces the brief's construction
values for the bit-reversal tanglegram at n = 8 (crt = 8) and
n = 16 (crt = 44) as sanity checks. Runtime is a few seconds.

## Disclosure

Crowded problem: 10 open PRs (#16, #48, #59, #115, #128, #135,
#154, #184, #211, #256) at lease time, with many recent submissions.
Handoff and review bodies were not read or used, no upstream code
was read or copied, and no Builds-on is claimed. Open work may
already certify crt >= 47 at n = 16, or a stronger value; the
progress claimed here is only against the brief's published
baseline of 44.
