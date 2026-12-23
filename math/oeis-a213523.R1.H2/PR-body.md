oeis-a213523.R1.H2 — subcases, explicitly non-progress (entry 244)

Stated H2: n>273118 implies exists integers
x y z, each>=-3 with 10|x+3 etc, and
40n+27=x^2+y^2+z^2. Proved subcases only:
conclusion for 273118<n<=293118 by
20000-entry certificate table (n,a,b,c),
forty chunks of 500 kernel-checked,
certificate 5(a^2+b^2+c^2)=2n+3(a+b+c)
giving x=10a-3 etc; families n=5t^2-3t
(t>=235) and n=10s^2-3s (s>=166), endpoint
criterion, necessary x^2<=40n+27, x%10=7,
Odd x. n>293118 outside families/criterion
and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
