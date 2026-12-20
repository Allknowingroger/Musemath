oeis-a271644.R1.H2.R1.H1 — subcases, explicitly non-progress (entry 219)

Stated H1: odd n>600, n neither 2u^2+v^2 (u>0) nor
u^2+5v^2 (u>0), implies n=w^2+x^2+y^2+z^2, w>0,
IsSquare (w*x+2*x*y+2*y*z).
Proved subcases only: three infinite families of odd
n>600 with the conclusion, plus the conclusion for
odd 600<n<=20000 satisfying the hypothesis, by a
9700-entry certificate table in ten chunks (2740
hypothesis-form entries of the first kind, 1182 of
the second, 5778 conclusion witnesses),
kernel-checked entry validity plus coverage.
n>20000 outside the families and full H1 untouched.
Lean v4.33.1 exit 0 (~1m54s), axioms [propext,
Classical.choice, Quot.sound] headlines, [propext]
table check, none coverage, no sorry/native_decide;
maxRecDepth raised for decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-218 (expired approval cards); not posted until
push read back verified.
