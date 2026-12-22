oeis-a264904.R1.H2 — subcases, explicitly non-progress (entry 227)

Stated H2: odd m>1 implies exists x, 0<x<m-x with
x^2+(m-x)^2 prime. Proved subcases only: conclusion
for odd 1<m<=10000 by 4999-entry Lucas-certificate
table in ten chunks kernel-checked validity+coverage;
criteria x=1, x=2, middle witness; necessary
conditions prime value 1 mod 4 and gcd(x,m)=1.
Odd m>10000 outside criteria and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised, decide+kernel
table checks disclosed.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker).
