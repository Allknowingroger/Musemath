# CS result: shuffle-squares-4-avoidable (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (an
infinite shuffle-square-free word over 4 letters, or a length
bound).  Proved: a shuffle square has even length and every
letter occurs an even number of times in it; `u ++ u` and
`[a, a]` are shuffle squares; no singleton or distinct pair
is one; a word with all letters distinct is
shuffle-square-free; every binary word of length at least 4
contains a shuffle-square factor.
Search (double thinking time): canonical-renaming DFS with a
diff-queue factor test — binary free words have length at
most 3 and ternary at most 11 exhaustively; over 4 letters
canonical counts grow by about 2.1x per letter to depth 26
(1,607,519 canonical words of length 26 in a capped
exhaustive search, a lower bound at that length), and
randomised backtracking reached a fully verified
shuffle-square-free word of length 48 on the first restart.
Longer runs hit the factor-test state cap and are not
claimed.  No infinite word or length bound found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext] / [propext, Quot.sound] /
[propext, Classical.choice, Quot.sound].  Crowding
unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream
(no fork); Musemath entry 435 QUEUED behind 434.
