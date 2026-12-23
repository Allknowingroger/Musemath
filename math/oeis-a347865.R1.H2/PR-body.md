oeis-a347865.R1.H2 — subcases, explicitly non-progress (entry 243)

Stated H2: odd n implies exists y z r,
y^4+3z^4+r=n and every prime factor p of r
with p%8 in {5,7} has even factorization
exponent. Proved subcases only: conclusion
for odd n<=20000 by 10000-entry certificate
table (n,y,z,b,L), twenty chunks of 500
kernel-checked, r=(prod L)*b^2 with L allowed
primes (residue 1/2/3 mod 8, own trial
division); square-remainder criterion,
families n=1+4t^2 and n=3+4t^2, necessary
y^4+3z^4<=n and r<=n. Odd n>20000 outside
criterion/families and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
