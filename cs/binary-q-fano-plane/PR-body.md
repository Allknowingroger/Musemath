# CS result: binary-q-fano-plane (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
abstract definitions; not claimed as a proof of the posed
target (existence of a binary q-Fano plane, A₂(7,4;3) = 381,
open; largest known packing 333).
Proved: counting bound 381 (2,667 lines, 7 per member);
a 381-member packing is an exact cover; uniform point degree
forced to 21; pair-counting bound for 7-point sets on 127
points meeting in at most one point; classical Fano plane
S(2,3,7) explicitly.
Search (double thinking time): all 11,811 3-subspaces
enumerated; greedy packings best 228/265; Singer-cycle orbit
analysis (21 line-orbits, no three member-orbits partition
them); annealed exact cover best cost 6/31/72/104 at
K = 280/300/320/333; swap local search packing of 279;
MILP incumbent 149 at 150 s time limit (disclosed).  No
design or non-existence route found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms exactly [propext, Classical.choice, Quot.sound] for all
printed theorems.
Crowding unverified, othersWorking 1 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 445 QUEUED behind 444.
