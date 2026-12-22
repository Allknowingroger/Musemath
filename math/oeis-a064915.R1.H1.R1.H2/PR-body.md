oeis-a064915.R1.H1.R1.H2 — subcases, explicitly non-progress (entry 228)

Stated H2: odd n>1410 implies exists primes p q with
n=p+q*2^2. Proved subcases only: conclusion for odd
1410<n<=20000 by 9295-entry witness table in ten
chunks kernel-checked validity+coverage (own
trial-division primality, q<=163); infinite families
p=3 and p=5 for prime q>=352; criteria n-8, n-12,
n-20 prime; necessary conditions p odd, p!=2,
4q<n, n%4=p%4. Odd n>20000 outside families/criteria
and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised, decide+kernel
table checks disclosed.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker).
