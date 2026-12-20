mo-144208.R1.H4.R1.H2.R1.H1 — subcases, explicitly non-progress (entry 222)

Stated H1: 4<=b, b<c, c+2<=2b, n%8=5 imply
(sum_{k<=n} k)^b != sum_{k<=n} k^c. Proved subcases
only: modulo 32, equality forces c odd and
(n%32=13, b%8=4) or (n%32=29, b%8=0), so the
inequality holds outside those classes; plus the
inequality for n<=29, b<=32 by a 64-entry
modular-certificate table (moduli 11, 13, 17),
kernel-checked validity and coverage. Surviving
classes with larger n/b and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised for
certificate-table decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-221 (expired approval cards); not posted until
push read back verified.
