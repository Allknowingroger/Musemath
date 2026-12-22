oeis-a151819.R1.H2 — subcases, explicitly non-progress (entry 232)

Stated H2: 7<=x<y implies x!+y! is not a square.
Proved subcases only: necessary conditions from a
prime p with x<2p, p<=x (y<2p and product
(x+1)...y = -1 mod p); witness-prime criterion
incl. v2 case; conclusion for 7<=x<=1000, all
y>x, by 994-entry table (6575 witnesses) in ten
chunks kernel-checked validity+coverage,
exceptional (10,12) mod 11.  x>1000 outside
criteria and full H2 untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised,
decide+kernel table checks disclosed.
Crowding unverified; handoffs not read/used;
nothing upstream (no fork blocker).
