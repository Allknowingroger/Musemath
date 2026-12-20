oeis-a282459.R1.H1 — subcases, explicitly non-progress (entry 225)

Stated H1: n>52, m=2n+1 with m%15=0 and restricted
residues mod 7,11,13,17,19 implies exists k>0,
2^k<m, m-2^k>1 composite. Proved subcases only:
structural criteria (m%11<>0 and m>1035, or m%13<>0
and m>4109, or m%19<>0 and m>262163; 2 primitive
mod 11,13,19) plus finite range 52<n<=20000 (only
40 satisfying n, explicit witnesses, kernel-checked
Boolean coverage). Remaining case and full H1
untouched.
Lean v4.33.1 exit 0, axioms standard only, no
sorry/native_decide; maxRecDepth raised and
decide +kernel for coverage check.
Crowding unverified; handoffs not read/used; nothing
upstream (no fork blocker). Queued behind entries
203-224 (expired approval cards); not posted until
push read back verified.
