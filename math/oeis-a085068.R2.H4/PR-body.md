oeis-a085068.R2.H4 — subcases, explicitly non-progress (entry 235)

Stated H4: s%3!=0 implies exists j with
3 | f^[j](16s+15), f x=(4x+2)/3.  Proved
subcases only: conclusion for s<=20000,
s%3!=0, by 13334-entry witness table (s,j),
j<=24, twenty-one chunks kernel-checked
validity+coverage; criterion s%9 in {1,2}
gives j=1; shifted identity f x+2=(4(x+2))/3;
necessary conditions j!=0, iterates strictly
increase, witness value >=16s+15.  s>20000
outside criterion and full H4 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised,
decide+kernel table checks disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork blocker).
