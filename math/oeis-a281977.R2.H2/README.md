# oeis-a281977.R2.H2 — subcases (entry 649, non-progress)

Stated step H2: for every odd `m`, there exist
`u Y Z W : ℕ` with `4*u^4 + Y^2 + Z^2 + W^2 = 2*m`
and `IsSquare (4*(-(Y:ℤ) + Z + 2*W) - 7*(u:ℤ)^2)`.

Maths loop restarted 2026-12-30 ("Restart maths
loop"), iteration 213 (the 2026-12-24 iteration
213 was cancelled with no result/entry consumed).
Genuine attempt (bounded, honest): stored scout
metadata from that cancelled iteration (batches
a-f, statement lines only) plus one fresh batch
a (8 deals, all released ok=True), then the desk
returned `steps_paused` on two consecutive deals,
so dealing stopped for this iteration; no working
lease or notes were taken, and the chosen problem
comes from stored scout metadata (batch a deal 7,
othersWorking 0, points 14), ID matched
character-for-character. Structural candidates
analysed/searched, released/not leased, no claim:
- mo-17058.R2.H2 — `n.choose k = m.factorial`
  classification: only (10,3) and (16,2) for
  n<=500 searched; Bertrand-prime case analysis
  (a prime p with n/2<p<=n in the numerator
  forces p<=m and p!<=2^n, bounding that case)
  leaves the prime-gap case k<=n-p open here.
- oeis-a286885.R1.H2.R1.H2 — ternary form
  `x^2+3y^2+54z^2=6n+1`: witnesses for every
  composite case 2001<=n<=6000 searched
  (max z=7), no genus-theory proof here.
- oeis-a395056.R1.H1.R1.H2 — Goldbach form
  `q+r=2p`: holds p<=20000 searched, no proof.
- oeis-a249902.R1.H2 — prime values of
  `2*3^k-1`, `2*3^k+1`, `(3^(k+1)-1)/2`:
  no fixed small divisor for k=12 mod 30 found
  by modular search, no elementary closure.
- oeis-a230252.R1.H2 / oeis-a133832.R1.H2 —
  prime-value forms, no construction.
Rest definition-opaque or research/open
(Collatz step, McKay, Tverberg, BSD, Poincare
in the fresh/stored batches).
For the chosen step: witness search covers every
odd m<=20001 outside Lean, u=0 sufficient for
9857 of 10001 values but not all, so the u=0
reduction does not close it; parametric families
cover only special m. No construction for
arbitrary odd m was found.

Result — explicitly non-progress
(`A281977H2Subcases.lean`):
- conclusion for odd m<4000 by a 2000-entry
  witness table (m,u,Y,Z,W,s) in eight chunks
  of 250, kernel-checked validity and coverage,
  max u=2, max Y/Z/W=81, max s=28;
- criterion m=Y^2+2*t^4 (witness u=0, Z=Y,
  W=2*t^2);
- necessary bounds on any witness.
Full H2 untouched.

Lean/Mathlib 4.33.1, `lake env lean` exit 0
(54s final warm, `checker-output-213.txt`),
no sorry/admit/native_decide (comment only),
raised maxRecDepth and decide+kernel disclosed,
no linter warnings in final run. First compile
run had two proof-script errors only (coverage
omega hypothesis, s*s vs s^2 rewrite), fixed
with no statement change; that run's sorryAx
not claimed.
Axioms exactly [propext, Classical.choice,
Quot.sound] finite_range/necessary_of_witness/
h2_subcase, [propext] criterion/table1_check,
none table1_cov.

Crowding (all-of-GitHub search 2026-12-30,
exact ID/title across PRs/issues/repos/code
path, metadata only, filtered programmatically,
no bodies/fragments read): exact
oeis-a281977.R2.H2 — 0 title matches, no code
path match, non-duplicate at exact level.
Variant oeis-a281977 is crowded: open PRs
#96055 (oeis-a281977.R1.H1) and #382656
(batch including oeis-a281977.R1.H2.R1.H2.R1,
whose title phrase was seen in metadata and
not used), closed reduction/sibling PRs
including #266730 (oeis-a281977.R2) and
#301208 (batch oeis-a281977.R3, title phrase
seen in metadata, not used). Exact-title
checks on the other structural candidates
above likewise showed only child-step PR
titles (mo-17058.R2.H2 has an open child-step
PR #355122; titles only, not used).
Handoffs/reviews/proof/PR bodies not read or
used. Nothing submitted upstream (no fork/gh).
Entry 649 QUEUED (head 648 posted, queue was
empty), not posted. Usage 79% at dispatch
(resets 5 Jan 18:18 GMT); end figure to be
measured by parent.
