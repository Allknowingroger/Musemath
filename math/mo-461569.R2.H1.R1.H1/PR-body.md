mo-461569.R2.H1.R1.H1 — subcases, explicitly non-progress (entry 238)

Stated H1: 125167<m, 2<=P, 2<=Q implies
(3m)^2 != 10^P + 10^Q + 16.  Proved
subcases only: P=Q impossible for m>=2
(5^P divides one of 3s-2, 3s+2 entirely);
necessary m even, P/Q not both even
(mod 11), m%1000 in
{168,182,318,332,668,682,818,832};
conclusion for 125167<m<=150000 by
200-entry candidate table in ten chunks,
kernel-checked validity+coverage.
m>150000 with P!=Q and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised,
decide+kernel checks disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork blocker).
