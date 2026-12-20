oeis-a300708.R1.H2 — subcases, explicitly non-progress (entry 226)

Stated H2: n>300 implies exists x y z w, z<=w,
n=x^2+y^2+z^2+w^2, (IsSquare x or IsSquare y),
IsSquare ((x:Integer)-y). Proved subcases only:
three infinite families (n=481+2t^2, n=545+2t^2,
n=2320+t^2) plus finite range 300<n<=10000 by
9700-entry witness table in ten chunks, kernel-checked
validity and coverage, explicit root certificates.
n>10000 outside families and full H2 untouched.
Lean v4.33.1 exit 0 (~80s), axioms [propext,
Quot.sound] headlines, no sorry/native_decide;
maxRecDepth raised for table decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-225 (expired approval cards); not posted until
push read back verified.
