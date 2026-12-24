# CS result: median-comparisons (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(2.94n upper bound for large n, or 2.01n lower bound).
Proved: below/above counts sum to 2k; k below and k above
certify the median; the median is unique; total wins and
losses each equal the number of comparisons, giving
counting lower bounds 2k (resp. 2k+1) when every
non-median element (resp. every element) both wins and
loses; explicit decision-tree strategies using at most 3
resp. 6 comparisons find the median of 3 resp. 5 distinct
values (kernel `decide` disclosed).
Search (double thinking time): exact poset-state minimax
gives optimal worst-case counts 3, 6, 10, 14 for
n = 3, 5, 7, 9; for n = 11 depths at most 14 are ruled
out and depth 15 did not finish in its bounded run, not
claimed.  Quickselect simulations gave mean ratios about
2.3–3.0, far from either bound.  No improved algorithm
or adversary lower bound found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms exactly [propext, Classical.choice, Quot.sound]
for all ten printed theorems.  Crowding unverified,
othersWorking 0, independently written, handoffs not read
or used.  Nothing submitted upstream (no fork); Musemath
entry 436 QUEUED behind 435.
