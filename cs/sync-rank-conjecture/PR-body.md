# CS result: sync-rank-conjecture (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(rank conjecture, open in general). Proved: empty word rank
n; rank monotone under appending/prepending; rank n implies
bijective; some letter rank at most n-1 or all letters
bijective; (n-r)^2 bound for r ≥ n-1 unless all letters
bijective (then every word rank n); explicit 4-state example
attaining lengths 4=(4-2)^2 at rank 2 and 9=(4-1)^2 at
rank 1. Exhaustive binary automata n=4 and ternary n=3 show
no violation with worst lengths attaining the bound; random
and hill-climbed automata n=5..10 found no violation;
Černý automata attain (n-1)^2.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
standard axioms. Crowding unverified, othersWorking 0,
independently written, handoffs not read or used. Nothing
submitted upstream (no fork); Musemath entry 425 QUEUED
behind 424.
