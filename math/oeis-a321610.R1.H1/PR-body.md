oeis-a321610.R1.H1 — subcases, explicitly non-progress (entry 234)

Stated H1: 9<=n implies a permutation f of
Fin (n/2) with (2i+1+2(n%2))^2+(2(f i)+2)^2
prime for all i.  Proved subcases only:
conclusion for 9<=n<=200 by 192-entry matching
table (ten chunks kernel-checked
permutation+primality+coverage, own trial
division primes<=283); identity/reversal
permutation criteria; necessary conditions
value =1 mod 4 and >=5.  n>200 outside
criteria and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised,
decide+kernel table checks disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork blocker).
