oeis-a078611.R2.H1 — subcases, explicitly non-progress (entry 245)

Stated H1: prime p>300, p%4=1, exists 0<k<p
with p-k and p+k both prime. Proved subcases
only: conclusion for p<=20000 by 19700-entry
certificate table (p,k,d) over p=301..20000,
forty chunks of at most 500 kernel-checked
(witness k<=486, own trial-division primality
of p-k and p+k; non-witness entries certify
p%4<>1 or a proper divisor); criteria
p-6/p+6 and p-12/p+12 prime; necessary k even
and k<=p-3. p>20000 outside criteria and full
H1 untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
