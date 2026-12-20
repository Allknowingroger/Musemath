oeis-a307981.R1.H2 — subcases, explicitly non-progress (entry 220)

Stated H2: n>200 implies n=x^3+2y^3+3z^3+w(w+1)(w+2)/6.
Proved subcases only: three infinite families of
n>200 with the conclusion, plus the conclusion for
200<n<=20000, by a 19800-entry witness table in ten
chunks, kernel-checked entry validity plus coverage.
n>20000 outside the families and full H2 untouched.
Lean v4.33.1 exit 0 (~2m21s), axioms [propext,
Classical.choice, Quot.sound] family_one, [propext,
Quot.sound] other headlines, [propext] table check,
none coverage, no sorry/native_decide; maxRecDepth
raised for decide checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-219 (expired approval cards); not posted until
push read back verified.
