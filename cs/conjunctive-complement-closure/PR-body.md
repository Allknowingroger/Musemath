# CS result: conjunctive-complement-closure (subcases, non-progress)

Explicitly non-progress Lean subcases under own explicit
definitions; not claimed as a proof of the posed target (whether
conjunctive languages are closed under complement, open; `{ww}`
the likely witness, itself not known conjunctive).
Proved: derivation monotone in fuel and in the rule set;
conjunctive languages closed under union (new start, two rules)
and intersection (new start, one rule with two conjuncts); every
finite language is conjunctive; empty and full languages are
conjunctive (full for a finite alphabet), so complement closure
holds whenever the complement is finite.
Search (double thinking time): random-restart hill-climbing over
small conjunctive grammars scored against `{ww}` to length 8
(best symmetric difference 22, a subset missing 22 words) and
against its complement to length 6 (best difference 11, all
non-`ww` words plus the 11 nonempty `ww` words).  No grammar for
`{ww}` and no complement construction found.

Lean/Mathlib 4.33.1 exit 0, no sorry/admit/native_decide,
axioms none / [propext, Quot.sound] /
[propext, Classical.choice, Quot.sound] as printed per theorem.
Crowding unverified, othersWorking 0 at lease, independently
written, handoffs not read or used.  Nothing submitted
upstream (no fork); Musemath entry 447 QUEUED behind 446.
