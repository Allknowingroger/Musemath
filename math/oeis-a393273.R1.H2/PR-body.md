oeis-a393273.R1.H2 — subcases, explicitly non-progress (entry 240)

Stated H2: 128<=n, j<=n implies
(nth prime (j+2) - nth prime (j+1))/2
<= n / sqrt (sqrt n).
Proved subcases only: conclusion for
128<=n<=10000 by certified list of
first 10003 primes (21 segment
completeness checks, own trial
division primes<=331, adjacent gaps
<=72, nth = list entry by induction);
gap<=84 criterion for n>=128 (RHS>=42);
necessary gap<=2*RHS+1, 3<=sqrt(sqrt n).
n>10000 outside criterion and full H2
untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
