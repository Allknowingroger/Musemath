oeis-a401805.R1.H2 — subcases, explicitly non-progress (entry 236)

Stated H2: prime p, p%6=1, 46807<p implies
exists m, (3m+1)(3m+2)+5<=p and
p-(3m+1)(3m+2), that +2, both prime.
Proved subcases only: conclusion for
p<=200000 by 6583-entry witness table (p,m),
m<=134, twenty chunks kernel-checked
validity+coverage (own trial division
primes<=447, soundness+completeness proved);
m=0/1 criteria; necessary 9m^2<p, twin pair
5,1 mod 6, lower>=5.  p>200000 outside
criteria and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised,
decide+kernel table checks disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork blocker).
