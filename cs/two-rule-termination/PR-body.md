# CS result: two-rule-termination (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(decidability of termination for two-rule string rewriting
systems).
Proved: a strictly decreasing natural measure, both rules
length-reducing, or a letter weighting making both
right-hand sides lighter each rule out an infinite rewrite
sequence; length-preserving systems over a finite alphabet
repeat a word along any infinite sequence; explicit growing
(0 → 01, 1 → 1) and looping (0 → 1, 1 → 0) nonterminating
systems.
Search (double thinking time): exhaustive classification of
all 3,486 binary two-rule systems with |l| ≤ 2, |r| ≤ 3 —
91 both length-reducing, 560 positive-weight-certified,
2,564 nonterminating by self-embedding derivation, 271
unresolved (deeper embedding search resolved none); random
larger systems split 93 / 515 / 1,905 / 487.  No decidability
route or undecidability gadget found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext, Quot.sound] / [propext] /
[propext, Classical.choice, Quot.sound] as printed.
Crowding unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream (no
fork); Musemath entry 443 QUEUED behind 442.
