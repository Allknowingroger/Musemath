oeis-a144590.R1.H2 — finite-range subcase, explicitly
non-progress (entry 214)

Stated H2: prime p>=5, p-2 and p-6 composite, exists prime
q and j>0 with q+j*(j+1)=p.
Bounded audit: j=1,2 give q=p-2,p-6, so witnesses need
j>=3 (proved); full statement is a prime-gap type
assertion at pronic shifts, no elementary full proof found.
Proved: conclusion for all such primes p<=50000 by
3168-entry chunked witness table (p,j), j<=42,
kernel-checked entry validity plus coverage with own
trial-division primality (soundness and completeness
proved).
Full H2 and p>50000 untouched.
Lean v4.33.1 exit 0 (~4m51s), axioms [propext,
Classical.choice, Quot.sound], no sorry/native_decide.
Crowding unverified; handoffs/reviews not read/used; nothing
upstream (no fork blocker). Queued behind entries 203-213
(expired approval cards); not posted until push read back
verified.
