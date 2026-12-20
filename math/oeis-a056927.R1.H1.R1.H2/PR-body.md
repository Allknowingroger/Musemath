oeis-a056927.R1.H1.R1.H2 — finite-range subcase, explicitly non-progress (entry 217)

Stated H2: even m>213, prime strictly between m^2 and
(m+1)^2 (Oppermann-type).
Proved subcase only: conclusion for even m<=2000,
894-entry witness table (m,p), p first prime above m^2
(within 87 throughout), six chunks, kernel-checked
entry validity (own trial-division primality over
primes <=2001, soundness+completeness proved) plus
coverage 214..2000. m>2000 and full H2 untouched.
Lean v4.33.1 exit 0 (~3m26s), axioms [propext,
Classical.choice, Quot.sound] headline, [propext]
table check, no sorry/native_decide; maxRecDepth
raised for decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-216 (expired approval cards); not posted until
push read back verified.
