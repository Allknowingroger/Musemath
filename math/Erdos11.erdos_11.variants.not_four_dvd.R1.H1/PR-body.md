Erdos11.erdos_11.variants.not_four_dvd.R1.H1 — subcases, explicitly non-progress (entry 230)

Stated H1: odd n>1 implies exists squarefree k and
l with n=k+2^l.  Proved subcases only: conclusion
for odd 1<n<=20000 by 9999-entry witness table
(n,l), l<=5, in ten chunks kernel-checked
validity+coverage (squarefreeness certified by no
prime square p*p, p<=139, dividing k=n-2^l);
criteria n-2/n-4/n-8 squarefree; prime-plus-power
family; necessary conditions k<n and l=0 or k odd.
Odd n>20000 outside criteria/family and full H1
untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised, decide+kernel
table checks disclosed.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker).
