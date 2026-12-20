oeis-a338686.R1.H2 — subcases, explicitly
non-progress (entry 215)

Stated H2: n>200, exists x y z, 1<=y, 2<=z,
x^5+y^2+z^2/7=n (natural division).
Bounded audit: no elementary full proof found.
Proved: three infinite families n=1+7t^2, 5+7t^2,
33+7t^2 (z=7t, exact division term) plus conclusion
for 200<n<=20000 by 19800-entry chunked witness table
(n,x,y,z), x<=5, y<=141, z<=374, kernel-checked entry
validity plus interval coverage.
Full H2 and n>20000 outside families untouched.
Lean v4.33.1 exit 0 (~3m31s; first compile killed by
service restart, retry passed), axioms [propext,
Classical.choice, Quot.sound] families, [propext,
Quot.sound] finite range, no sorry/native_decide.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-214 (expired approval cards); not posted until
push read back verified.
