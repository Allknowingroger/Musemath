# CS result: shuffle-square-two-cuts (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(every even-count binary word cut into three pieces and
reassembled to a shuffle square, open).
Proved: shuffle squares are closed under append and have
even letter counts; words with at most four runs, and words
in which one letter occurs exactly twice, need at most two
cuts. Exhaustive search found one cut suffices for all
even-count binary words up to length 22; no counterexample
in random words up to length 40.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
standard axioms. Crowding unverified, independently
written, handoffs not read or used. Nothing submitted
upstream (no fork); Musemath entry 411 QUEUED behind 410.
