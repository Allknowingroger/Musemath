oeis-a235712.R1.H1 — finite-range subcase, non-progress (entry 209)

Stated H1: prime q>=7, q%5=1, exists prime p<q with 2^p+1
not a square in ZMod q. Proved only for q<=20000, explicitly
non-progress; full H1 untouched. Witness p is one of
5,7,11,13,17,19,23,29,31,37,41,43 (p<=29 suffices in range),
certified by Euler criterion (2^p+1)^((q-1)/2) = -1 mod q,
kernel-checked in two range chunks with own trial-division
primality test (completeness proved). Lean v4.33.1 exit 0,
axioms [propext, Classical.choice, Quot.sound], no
sorry/native_decide. Crowding unverified; handoffs/reviews
not read/used; nothing upstream (no fork). Queued behind
entries 203-208 (expired approval cards).
