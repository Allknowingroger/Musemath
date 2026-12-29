# CS result: kolakoski-complement (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
finite-word definitions; not claimed as a proof of the posed
target (can ones and twos be swapped in the Kolakoski sequence;
the infinite sequence, shifts and density are untouched).
Proved: complement is an involution with no nonempty fixed word;
complementing a run expansion swaps the starting symbol and keeps
run lengths; finite exact self-describing words are only `[]` /
`[1]` and their complements are not self-describing; the
complement of a Kolakoski prefix is not a swapped-start
Kolakoski prefix.
Search (double thinking time): word generated to length
2,000,000, density of ones 0.499976, runs of complement equal the
original word (checked to 100,000), complement prefix of length
768 occurs in the original within 20,000,000 terms.  No answer
to the posed question found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext] / [propext, Quot.sound] as printed per theorem.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 449 QUEUED behind 448.
