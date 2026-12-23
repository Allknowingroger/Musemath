mse-2751545.R1.H2 — subcases, explicitly non-progress (entry 241)

Stated H2: 3000<n implies exists a p,
p prime, 8n+6=a^2+2p.
Proved subcases only: conclusion for
3000<n<=10000 by 7000-entry witness
table (n,b), a=2b, p=4n+3-2b^2,
fourteen chunks kernel-checked, own
trial division divisors 2..200;
criterion 4n+3=p+2b^2 with p prime
(corollaries 4n+3/4n+1/4n-5 prime);
necessary a even, a^2<8n+6, p odd.
n>10000 outside criterion and full H2
untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
