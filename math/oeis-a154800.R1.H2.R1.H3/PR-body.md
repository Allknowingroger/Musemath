oeis-a154800.R1.H2.R1.H3 — subcases, explicitly non-progress (entry 231)

Stated H3: k>=334, 6k+1 not prime implies exists
a<b, a+b+1=k, 6a+5 and 6b+5 prime.  Proved
subcases only: conclusion for 334<=k<=10000 by
9667-entry witness table (k,a), a<=38, in twenty
chunks kernel-checked validity+coverage (primality
by own trial division, primes <=347, soundness
proved); criteria 6k-1/6k-7/6k-13 prime; family
k=b+1 with 6b+5 prime; necessary conditions
(6a+5)+(6b+5)=6k+4 and 2a+1<k.  k>10000 outside
criteria/family and full H3 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised, decide+kernel
table checks disclosed.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker).
