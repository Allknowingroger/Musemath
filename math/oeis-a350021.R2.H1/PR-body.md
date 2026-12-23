oeis-a350021.R2.H1 — subcases, explicitly non-progress (entry 247)

Stated H1: 0<n, not 4|n, exists w z s k with
2^k<=s and 2n=2w^4+s^2+(2^k)^2+2z^2. Proved
subcases only: conclusion for n<=20000 by
20000-entry certificate table (n,w,z,s,k) over
n=1..20000, forty chunks of 500 kernel-checked
(4|n entries dummies; w<=11, z<=141, s<=199,
k<=7); families n=z^2+4 (z odd), n=z^2+5
(z even); criteria n=z^2+4 / n=z^2+5; necessary
w^4<=n, z^2<=n, s^2<=2n, (2^k)^2<=2n,
1<=k => Even s. n>20000 outside
families/criteria and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; decide+kernel disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork).
