oeis-a230596.R2.H1 — subcases, explicitly non-progress (entry 239)

Stated H1: 100<=n, 8n-15 and 8n+17 prime
implies a split n=x+y+z, 0<x<=y<=z, xyz
triangular, 8x+1=p^2 with p prime, p!=2.
Proved subcases only: conclusion for
100<=n<=20000 by 415-entry witness table
(p<=13), kernel-checked validity and
ten-chunk coverage (own trial-division
primality, soundness+completeness);
x=1/x=3 criteria; necessary p odd, 3<=p,
3x<=n, 1<=t.  n>20000 outside criteria
and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only,
no sorry/native_decide; maxRecDepth
raised, decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
