oeis-a077028.R1.H2.R1.H1 — FULL proof (entry 210)

Stated H1: n not in {0,1,6,30,54}, 999<n<=1499, exists k<=n
with k*(n-k)+1 prime. Proved in full: for every such n some
k<61 works, kernel-checked over five range chunks with own
trial-division primality test proved sound (via
Nat.prime_def_le_sqrt). Lean v4.33.1 exit 0 (~48s), axioms
[propext, Classical.choice, Quot.sound], none for chunk
checks, no sorry/native_decide. Crowding unverified;
handoffs/reviews not read/used; nothing upstream (no fork
blocker). Queued behind entries 203-209 (expired approval
cards); not posted until push read back verified.
