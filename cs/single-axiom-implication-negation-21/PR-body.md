# CS result: single-axiom-implication-negation-21 (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (whether
`CCCpNqrCCCCsNstCrqCsq` with substitution and modus ponens derives
every implication/negation tautology).
Proved: the candidate axiom is a tautology; derivability is
sound for Boolean evaluation; and weakening `CpCqp` is derivable,
by an explicit condensed-detachment derivation replayed step by
step.
Search (double thinking time): condensed-detachment BFS derived
305 formulas in 6 rounds (size cap 80) and 7,928 in 7 rounds
(cap 100), with `CpCqp` at round 6 but no `Cpp`, Clavius,
contraposition, double-negation, syllogism or distribution
target by round 7 (round 8 timed out incomplete, not used);
exhaustive two-valued countermodel search (128 algebras) found
no countermodel refuting `Cpp`, and three-valued hill-climbing
reached 6 axiom violations, no countermodel.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms [propext] / none as printed.
Crowding unverified, othersWorking 0, independently written,
handoffs not read or used.  Nothing submitted upstream (no
fork); Musemath entry 442 QUEUED behind 441.
