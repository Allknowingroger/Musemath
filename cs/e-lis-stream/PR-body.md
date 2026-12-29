# CS result: e-lis-stream (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (polylog-space
randomized 2-approximation of LIS length in one pass, open;
deterministic Θ̃(√n), randomized lower bounds Ω(log² n)-type).
Proved: basic LIS bounds (length, pairwise-increasing lists,
`range n`, nonempty, append monotonicity); a deterministic streaming
state determining a 2-approximation output for every suffix must
distinguish prefixes some suffix separates by a factor > 2, hence is
injective on `range (3^k)` — a logarithmic fooling family.
Search (double thinking time): exact deterministic
distinguishability cliques only size 2 at m = 3, 4 (larger runs
killed/timed out incomplete, disclosed); reservoir sampling loses a
polynomial factor on random inputs; patience profiles 64/128/256
for n = 7/8/9.  No polylog algorithm or polynomial lower bound found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext, Quot.sound] / [propext, Classical.choice, Quot.sound]
as printed per theorem.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 448 QUEUED behind 447.
