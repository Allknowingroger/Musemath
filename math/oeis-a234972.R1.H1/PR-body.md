oeis-a234972.R1.H1 — subcases, explicitly non-progress (entry 221)

Stated H1: primes q=2r+1, r prime, 7<q, q%7 not in
{1,2,4} imply some prime p<q with 2^p-1 nonsquare in
ZMod q. Proved subcases only: p=2 and p=3 never work
(3 and 7 always squares, quadratic reciprocity);
structural criteria (q square in ZMod 31 gives p=5,
q square in ZMod 127 gives p=7); conclusion for all
such q<=50000 by kernel-checked Euler-criterion
witnesses p<=29 in ten chunks. q>50000 outside the
criteria and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised for decide
checks.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-220 (expired approval cards); not posted until
push read back verified.
