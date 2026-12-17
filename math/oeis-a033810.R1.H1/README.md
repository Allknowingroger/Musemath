# oeis-a033810.R1.H1 — subcases (explicitly non-progress)

Target H1: for all n ≥ 1000, birthday-collision probability with the
brief's explicit asymptotic number of people is at least 1/2.

Proved in `A033810Subcases.lean` (sorry-free, standard axioms only,
exact rational computation, no native_decide), for our own
pDistinct n k = ∏ i<k, (n-i)/n over ℚ: product formula,
nonnegativity, pDistinct ≤ 1, antitonicity in k, monotonicity in n,
union bound 1 - pDistinct n k ≤ k(k-1)/(2n) (hence k(k-1) ≤ n
implies 1/2 ≤ pDistinct n k), and exact thresholds (365, 23),
(100, 13), (1000, 38), with 23 least for 365 days.

Asymptotic H1 untouched. Explicitly non-progress. Crowding
unverified (desk metadata carries no open-PR count); handoff/review
bodies not read or used; independently written.
