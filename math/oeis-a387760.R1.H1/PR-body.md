oeis-a387760.R1.H1 — full proof (entry 216)

Stated H1: k<=256, both 64*3^k-1 and 64*3^k+1 prime
iff k in {1,7}.
Proved in full: k=1 gives 191/193, k=7 gives
139967/139969 (norm_num); every other k<=256 has a
proper divisor certificate for one of the two numbers,
255-entry table in five chunks, kernel-checked entry
validity plus coverage of 0..256 excluding 1,7.
Largest certificate divisor 45001267.
Lean v4.33.1 exit 0 (~10s), axioms [propext,
Classical.choice, Quot.sound] h1, none coverage,
[propext] table check, no sorry/native_decide.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-215 (expired approval cards); not posted until
push read back verified.
