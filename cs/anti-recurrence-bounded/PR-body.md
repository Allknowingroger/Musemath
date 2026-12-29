# CS result: anti-recurrence-bounded (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target
(boundedness of the anti-recurrence discrepancy
`Aₙ - (kτ + 1)n` for positive integral coefficient vectors).
Proved: the `A`-gap is at least `kτ`, so the discrepancy drops
by at most `1` per step (at most `t` over `t` steps); linear
lower bound `A (n+1) ≥ A 1 + n * kτ`; a uniform `B`-gap bound
`G` bounds the `A`-gap by `k * G * τ`; exact discrepancy
identity in terms of the ranks `t m = B (m+1) - (m+1)`.
Search (double thinking time): finite-horizon stabilisation
for all coefficient vectors `k ∈ {2,3,4}`, `aᵢ ≤ 5`, `n ≤ 300`
— worst discrepancy range widths 14/18/23; selected larger
vectors to `n = 5000` had stable window ranges, no growth;
no boundedness proof found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext]/[propext, Quot.sound]/
[propext, Classical.choice, Quot.sound] as printed.
Crowding unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream (no
fork); Musemath entry 441 QUEUED behind 440.
