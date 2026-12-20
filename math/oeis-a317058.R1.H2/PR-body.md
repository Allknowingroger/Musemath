oeis-a317058.R1.H2 — structural criterion and finite-range
subcase, explicitly non-progress (entry 212)

Stated H2: n>=2, n+1 composite squarefree, sum_{i=1}^n i^n
not congruent n mod (n+1). Full statement is equivalent to
no Carmichael+Giuga number m=n+1 (sum mod p is 0 if
p-1 not | n, else -(m/p)); no elementary full proof found.
Proved: conclusion whenever some prime divisor p of n+1 is
good (p-1 not | n or (n+1)/p % p != 1), and for all
n+1<=5000 by 2372-entry chunked witness table of good prime
divisors, kernel-checked with own trial-division primality
(soundness proved) and squarefree checks (completeness
proved). Full H2 and n+1>5000 untouched.
Lean v4.33.1 exit 0 (~1m22s), axioms [propext,
Classical.choice, Quot.sound], no sorry/native_decide.
Crowding unverified; handoffs/reviews not read/used; nothing
upstream (no fork blocker). Queued behind entries 203-211
(expired approval cards); not posted until push read back
verified.
