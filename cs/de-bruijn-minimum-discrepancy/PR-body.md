# CS result: de-bruijn-minimum-discrepancy (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(minimum discrepancy of de Bruijn sequences: at least `n`,
`n` attainable for `k = 2`, `n + 1` for every `k`, conjectured
`n` except `n = 2`, `k = 3, 4`).
Proved: monotonicity of the discrepancy bound, discrepancy at
most the length, the run lower bound (a constant length-`n`
segment forces discrepancy at least `n`), and explicit de
Bruijn examples of discrepancy `3` for `(k,n) = (3,2), (4,2)`,
`2` for `(5,2)` and `3` for `(3,3)`.
Search (double thinking time): exact enumeration minima
`(2,4): 4`, `(2,5): 5`, `(3,2): 3`, `(4,2): 3`, `(3,3): 3`,
matching the conjecture including exceptions;
discrepancy-pruned backtracking found discrepancy-`n` examples
for `(6,2), (4,3), (3,4)` where successor-swap annealing had
stalled at `n + 1`; larger parameters hit node caps incomplete,
not claimed.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext]/[propext, Quot.sound]/
[propext, Classical.choice, Quot.sound] as printed.
Crowding unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream (no
fork); Musemath entry 440 QUEUED behind 439.
