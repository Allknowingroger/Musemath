oeis-a005843.R2.H2.R2.H1 — subcases, explicitly non-progress (entry 246)

Stated H1: n>51, exists prime p<=n with
2n < (2n-p).minFac^3. Proved subcases only:
conclusion for n<=10000 by 9949-entry
certificate table (n,p) over n=52..10000,
twenty chunks of at most 500 kernel-checked
(witness p<=173, 2n-p prime, own trial-division
primality divisors 2..200, minFac of prime =
itself); criterion 2n-p prime with cube >2n;
necessary 1<2n-p, every prime divisor q of
2n-p has 2n<q^3, p odd gives 2n-p odd.
n>10000 outside criterion and full H1 untouched.
Lean v4.33.1 exit 0, axioms standard
only, no sorry/native_decide;
decide+kernel checks disclosed.
Crowding unverified; handoffs not
read/used; nothing upstream (no fork).
