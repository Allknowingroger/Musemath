oeis-a321576.R3.H1 — non-Wieferich SUBCASE, non-progress (entry 204)

Not a proof of H1. Proves x^p != 2 in ZMod (2^p-1) for every
non-Wieferich odd prime p, for p=2, and hence for every prime
p<=1000 (kernel-checked table, own trial-division primality).
Method: a prime divisor q of 2^p-1 has ord_q(2)=p, so 2p|q-1;
reducing x^p=2 mod q and raising to 2k (q=2kp+1) gives p|k, so
q=1 mod 2p^2 for all q|2^p-1, forcing 2^(p-1)=1 mod p^2.
Wieferich primes (1093, 3511 known) and full H1 untouched.
Crowding unverified; handoffs/reviews not read/used; nothing
upstream (no fork). Disclosure: first table compile OOM-killed
with Nat.Prime decidability; final uses trial-division test.
