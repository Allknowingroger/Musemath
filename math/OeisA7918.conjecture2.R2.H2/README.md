# OeisA7918.conjecture2.R2.H2 — subcases (explicitly non-progress)

Stated H2: for `17 ≤ n`,
`(n : ℝ) / Real.log n ≤ Nat.primeCounting n`
(Rosser-type prime-counting lower bound).
Bounded audit: Mathlib's Chebyshev
`Chebyshev.pi_ge` has constant `log 2 < 1`,
insufficient, and no elementary full proof
was found.  This entry proves honestly
non-progress subcases:

* the conclusion for every `17 ≤ n ≤ 100000`,
  by 66 checkpoints `(m, K, M)` covering
  `[17, 100000]`, each carrying the segment
  of primes in `(prev_m, m]` (9592 primes in
  all, own trial division by primes `≤ 317`,
  soundness proved, kernel-checked in 17
  chunks), so `K ≤ π n` for `m ≤ n`, and the
  integer check
  `(512*K)^512 ≤ m*(512*K-M)^512`
  (kernel-checked), which via
  `exp y ≤ 1/(1-y)` gives `M/K ≤ log m`;
* a checkpoint criterion: if `K ≤ π n`,
  `n ≤ M` and `M/K ≤ log n` then the
  conclusion holds at `n`;
* necessary conditions: the conclusion at
  `n ≥ 17` implies `n ≤ π n * log n`, and
  `7 ≤ π n` for `n ≥ 17`.

`n > 100000` outside the criterion and the
full H2 are untouched.  Definitions are
standard (`Nat.primeCounting`, `Real.log`).

Verification: Lean v4.33.1 / Mathlib v4.33.1
pinned, `lake env lean` exit 0 (3m14s;
checker-output-49.txt in the loop workspace),
no `sorry`/`admit`/`native_decide`, `#print
axioms` [propext, Classical.choice, Quot.sound]
for finite_range, criterion,
necessary_of_conclusion, seven_le_primeCounting
and H2_subcase, [propext] for checkpoints_ok,
none for checkpoints_cov.  `maxRecDepth`
raised and `decide +kernel` checks disclosed;
one linter warning.  Compile: a first design
checking checkpoint counts by filtering the
full prime list was OOM-killed, as was an
11-entry-chunk segment version; replaced by
4-entry chunks, then proof-script errors only
fixed, no statement change.  One Lean file,
no claim.json.
Crowding unverified (desk metadata carries
no open-PR count; othersWorking 0, points
21, lease prefix 3f4c3855, PLAN note
#3002205, result note #3002876); handoffs/
reviews not read or used; independent work.
Nothing submitted upstream (no fork blocker).

Scouting disclosure: eight fresh sequential
step-deal batches a–h (cap ~8 set before
scouting; 8 deals each; statement-lines
only; JSONDecodeError a4/c0/h3; lease IDs
saved immediately to leases49.log; all
scout releases ok=True; oeis-a092938 not
re-leased; no proof/PR/handoff bodies
read).  Assessed not taken: open/research/
definition-opaque batch candidates, incl.
oeis-a116020.R1.H2 (no small factor for many
n), oeis-a124868.R1.H2 Goldbach-type,
oeis-a054925.R2.H2 (sequence opaque).
