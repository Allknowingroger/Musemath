# CS result: pure-dejean-words-all (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(cleaner form of Dejean's theorem).
Proved: monotonicity in the exponent bound; prefixes/factors
of avoiding words avoid; periods add and multiply; below
exponent 2 no equal adjacent letters and every periodic factor
has length `< 2 * p`; no binary word of length 4 avoids
exponent above 7/4, length 3 attainable; explicit length-21
ternary and quaternary words avoiding exponent above 7/4 and
7/5.
Search (double thinking time): randomised greedy stuck at
lengths 67/183/84 (binary/ternary/quaternary at threshold,
500 restarts), randomised backtracking reached length 500 in
all three; canonical counts to lengths 18/16; below-threshold
exhaustive maxima 3 (binary 7/4), 37 (ternary 5/3), 114
(quaternary 4/3).  No morphism/general construction found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms none/[propext, Quot.sound]/[propext, Classical.choice,
Quot.sound] as printed.  Crowding unverified, othersWorking 0,
independently written, handoffs not read or used.  Nothing
submitted upstream (no fork); Musemath entry 438 QUEUED
behind 437.
