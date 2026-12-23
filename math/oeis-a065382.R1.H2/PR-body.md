oeis-a065382.R1.H2 — subcases, explicitly non-progress (entry 242)

Stated H2: 250<n implies exists prime p,
n(n+1)/2 < p <= (n+1)(n+2)/2.
Proved subcases only: conclusion for
250<n<=10000 by 9750-entry Lucas-certificate
table (n,p,a,fac), twenty chunks of at most
500 kernel-checked, fac primes <=5000 by own
trial division, witnesses with p-1
5000-smooth; criteria T_{n+1} prime or
T_n+1 prime; necessary p odd, p<=T_n+n+1.
n>10000 outside criteria and full H2
untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
