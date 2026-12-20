oeis-a066674.R1.H1 — Pocklington criterion and finite-range
subcase, explicitly non-progress (entry 213)

Stated H1: prime p, p%3=1, exists prime q, q%p=1, q<p^2.
Bounded audit: least prime in progression 1 mod p below p^2
is Linnik-type; cyclotomic prime factors can a priori all
exceed p^2; no elementary full proof found.
Proved: Pocklington criterion (k<p, 2^(kp)=1 mod kp+1,
gcd(2^k-1,kp+1)=1 via own powmod, soundness proved, implies
kp+1 prime), and conclusion for all such primes p<=50000
by 2556-entry chunked witness table (p,k), k<=78,
kernel-checked entry validity plus coverage with own
trial-division primality (completeness proved).
Full H1 and p>50000 untouched.
Lean v4.33.1 exit 0 (~2m18s), axioms [propext,
Classical.choice, Quot.sound], no sorry/native_decide.
Crowding unverified; handoffs/reviews not read/used; nothing
upstream (no fork blocker). Queued behind entries 203-212
(expired approval cards); not posted until push read back
verified.
