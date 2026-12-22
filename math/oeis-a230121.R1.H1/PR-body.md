oeis-a230121.R1.H1 — subcases, explicitly non-progress (entry 229)

Stated H1: n%5=0, n>5 implies exists 0<x<=y<=z,
x+y+z=n, triangular numbers of x,y,z sum to a
triangular number. Proved subcases only: conclusion
for n%5=0, 5<n<=20000, by 3999-entry witness table
in ten chunks kernel-checked validity+coverage
(x<=28); t=z+1 criterion
x*(x+3)+y*(y+3)=2*n+2; necessary conditions z<t and
odd-square identity. n>20000 outside criterion and
full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised, decide+kernel
table checks disclosed.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker).
