oeis-a343460.R1.H2 — subcases, explicitly non-progress (entry 218)

Stated H2: n>300, n=x^6+y^3+z(3z+1)/2+2^k, k>0.
Proved subcases only: three infinite families
(n=2^k+2, n=y^3+9, n=2^k+1) plus finite range
300<n<=20000 by 19700-entry witness table in ten
chunks, kernel-checked entry validity plus coverage.
n>20000 outside families and full H2 untouched.
Lean v4.33.1 exit 0 (~2m53s), axioms [propext,
Classical.choice, Quot.sound] families, [propext,
Quot.sound] finite range, no sorry/native_decide;
maxRecDepth raised for decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-217 (expired approval cards); not posted until
push read back verified.
